/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Separation.CompletelyRegular
public import LeanPool.MandelbrotLocalConnectivity.SfA
public import LeanPool.MandelbrotLocalConnectivity.SfE
public import LeanPool.MandelbrotLocalConnectivity.UzC
public import Mathlib.Topology.Covering.Deck
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
public import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# A hyperbolic surface with bounded functions and without homomorphisms to `ℚ` is simply connected

* `exists_deck`: the deck group of a covering by a simply connected space is transitive on the
  fibers;
* `finite_ab`: if the base has finitely generated `H₁` and no nonzero homomorphism `π₁ → ℚ`, then
  the abelianization of the deck group is finite;
* **`simply`**: let `P : 𝔻 → U` be a covering map onto `U`, and `f` a bounded holomorphic function
  on `𝔻` with `f' ≠ 0` that is constant on the fibers of `P`. If `H₁(U)` is finitely generated and
  there is no
  nonzero homomorphism `π₁(U) → ℚ`, then `U` is simply connected.

(It says that the fundamental group of such a surface is locally indicable; proof by Blaschke
products over the orbits of the deck group.)
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Sf
open MLC.Uz

/-! ## 1. The deck group -/

/-- a finitely generated abelian group without homomorphisms to `ℚ` is finite -/
lemma finite_of_no_hom {A : Type} [CommGroup A] [Group.FG A]
    (h : ∀ φ : A →* Multiplicative ℚ, φ = 1) : Finite A :=
  by
  obtain ⟨ι, j, _, _, p, hp, e, ⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : IsEmpty j := by
    by_contra hj
    rw [not_isEmpty_iff] at hj
    obtain ⟨j₀⟩ := hj
    let φ : A →* Multiplicative ℚ :=
      ((AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)).comp
            ((Pi.evalMonoidHom _ j₀).comp (MonoidHom.fst _ _))).comp
        E.toMonoidHom
    have h1 := DFunLike.congr_fun (h φ) (E.symm (fun _ => Multiplicative.ofAdd 1, 1))
    have h2 :
      φ (E.symm (fun _ => Multiplicative.ofAdd 1, 1)) =
        Multiplicative.ofAdd ((1 : ℤ) : ℚ) :=
      by
      simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply];
      rfl
    rw [h2] at h1
    have h3 : ((1 : ℤ) : ℚ) = 0 := h1
    norm_num at h3
  exact Finite.of_equiv _ E.symm.toEquiv

section deck
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {P : E → X} (hP : IsCoveringMap P)
include hP

omit [LocallyPathConnectedSpace E] in
lemma deck_ext {g h : deck P} {z : E} (e : (g : E ≃ₜ E) z = (h : E ≃ₜ E) z) : g = h :=
  Subtype.ext
    (Homeomorph.ext
      (congrFun (hP.eq_of_comp_eq g.val.continuous h.val.continuous
          (g.property.trans h.property.symm) z e)))

lemma exists_deck {z w : E} (e : P z = P w) : ∃ g : deck P, (g : E ≃ₜ E) z = w :=
  by
  obtain ⟨a, ⟨a1, a2⟩, -⟩ :=
    hP.existsUnique_continuousMap_lifts (⟨P, hP.continuous⟩ : C(E, X)) z w e.symm
  obtain ⟨b, ⟨b1, b2⟩, -⟩ :=
    hP.existsUnique_continuousMap_lifts (⟨P, hP.continuous⟩ : C(E, X)) w z e
  have a2' : P ∘ a = P := a2
  have b2' : P ∘ b = P := b2
  have h1 : b ∘ a = id :=
    hP.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id
      (by rw [← comp_assoc, b2', a2', comp_id]) z (by simp [a1, b1])
  have h2 : a ∘ b = id :=
    hP.eq_of_comp_eq (a.continuous.comp b.continuous) continuous_id
      (by rw [← comp_assoc, a2', b2', comp_id]) w (by simp [a1, b1])
  exact
    ⟨⟨{ toFun := a, invFun := b, left_inv := congrFun h1, right_inv := congrFun h2,
          continuous_toFun := a.continuous, continuous_invFun := b.continuous },
        a2'⟩,
      a1⟩

/-- loops act by deck transformations -/
lemma exists_loops (z : E) :
    ∃ m : FundamentalGroup X (P z) → deck P, Surjective m ∧ ∀ g h, m (g * h) = m h * m g :=
  by
  let _ := hP.fundamentalGroupMulAction (P z)
  let z₀ : P ⁻¹' {P z} := ⟨z, rfl⟩
  have key :
    ∀ (d : deck P) (g : FundamentalGroup X (P z)) (e e' : P ⁻¹' {P z}),
      (d : E ≃ₜ E) e = e' → (d : E ≃ₜ E) (g • e : P ⁻¹' {P z}) = (g • e' : P ⁻¹' {P z}) :=
    fun d g e e' he =>
    by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have h1 : ∀ e : P ⁻¹' {P z}, ((g • e : P ⁻¹' {P z}) : E) = hP.monodromy (.mk γ) e :=
      fun e => by rw [hγ]; rfl
    rw [h1, h1, hP.coe_monodromy_mk]
    have hs : ∀ e : P ⁻¹' {P z}, γ 0 = P e := fun e => γ.source.trans e.property.symm
    have h2 := hP.liftPath_lifts γ.toContinuousMap e (hs e)
    have h3 := hP.liftPath_zero γ.toContinuousMap e (hs e)
    exact
      (hP.monodromy_eq_apply_one (Γ :=
          (⟨(d : E ≃ₜ E), d.val.continuous⟩ : C(E, E)).comp (hP.liftPath γ.toContinuousMap e
              (hs e)))
          (by
            change P ∘ (d : E ≃ₜ E) ∘ (hP.liftPath γ.toContinuousMap e (hs e)) = γ
            rw [← comp_assoc, d.property]; exact h2)
          (by
            change (d : E ≃ₜ E) (hP.liftPath γ.toContinuousMap e (hs e) 0) = e'
            rw [h3, he])).symm
  have hm :
    ∀ g : FundamentalGroup X (P z), ∃ d : deck P, (d : E ≃ₜ E) z = (g • z₀ : P ⁻¹' {P z}) :=
    fun g => exists_deck hP (g • z₀ : P ⁻¹' {P z}).property.symm
  choose m hm using hm
  refine ⟨m, fun d => ?_, fun g h => deck_ext hP (z := z) ?_⟩
  · obtain ⟨c⟩ : Nonempty (Path z ((d : E ≃ₜ E) z)) := ⟨PathConnectedSpace.somePath _ _⟩
    have hd : P ((d : E ≃ₜ E) z) = P z := congrFun d.property z
    let γ : Path (P z) (P z) := (c.map hP.continuous).cast rfl hd.symm
    refine ⟨.fromPath (.mk γ), deck_ext hP (z := z) ?_⟩
    rw [hm]
    exact
      hP.monodromy_eq_apply_one (γ := γ) (e := z₀) (Γ :=
          c.toContinuousMap) rfl c.source |>.trans c.target
  · change _ = (m h : E ≃ₜ E) ((m g : E ≃ₜ E) z)
    rw [hm, hm, key (m h) g z₀ (h • z₀) (hm h), mul_smul]

/-- the abelianization of the deck group -/
theorem finite_ab {r : ℕ} (hG : HGen r X) (z : E)
    (hN : ∀ φ : FundamentalGroup X (P z) →* Multiplicative ℚ, φ = 1) :
    Finite (Group.Abelianization (deck P)) ∧ ∀ φ : deck P →* Multiplicative ℚ, φ = 1 :=
  by
  obtain ⟨m, hm, hm'⟩ := exists_loops hP z
  have hom :
    ∀ {K : Type} [CommGroup K] (φ : deck P →* K),
      ∃ ψ : FundamentalGroup X (P z) →* K, ∀ g, ψ g = φ (m g) :=
    fun φ =>
    ⟨MonoidHom.mk' (fun g => φ (m g)) fun g h => by rw [hm', map_mul, mul_comm], fun _ =>
      rfl⟩
  have h1 : ∀ φ : deck P →* Multiplicative ℚ, φ = 1 := fun φ =>
    by
    obtain ⟨ψ, hψ⟩ := hom φ
    refine MonoidHom.ext fun d => ?_
    obtain ⟨g, rfl⟩ := hm d
    rw [← hψ, hN ψ]; rfl
  refine ⟨?_, h1⟩
  have hsurj : Surjective (Group.Abelianization.of (G := deck P)) :=
    QuotientGroup.mk'_surjective _
  obtain ⟨ψ, hψ⟩ := hom (Group.Abelianization.of (G := deck P))
  have h2 : Surjective (Group.Abelianization.lift ψ) := fun x =>
    by
    obtain ⟨d, rfl⟩ := hsurj x
    obtain ⟨g, rfl⟩ := hm d
    exact ⟨Group.Abelianization.of g, by rw [Group.Abelianization.lift_apply_of, hψ]⟩
  obtain ⟨s, -, hs⟩ := gens_map _ h2 (hG.at (P z))
  have : Group.FG (Group.Abelianization (deck P)) := Group.fg_iff.2 ⟨s, hs, s.finite_toSet⟩
  refine finite_of_no_hom fun φ => ?_
  have h3 := h1 (φ.comp Group.Abelianization.of)
  refine MonoidHom.ext fun x => ?_
  obtain ⟨d, rfl⟩ := hsurj x
  exact DFunLike.congr_fun h3 d
end deck

/-! ## 2. A trivial character -/

theorem Act.exists_triv {G : Type} [Group G] {ρ : G → ℂ → ℂ} (A : Act G ρ) [Countable G]
    [Finite (Group.Abelianization G)] (hne : ∀ p, ‖p‖ < 1 → ∃ z, ‖z‖ < 1 ∧ bl ρ p z ≠ 0) :
    ∃ (p : ℂ) (B : ℂ → ℂ), ‖p‖ < 1 ∧ DifferentiableOn ℂ B (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1,
        ‖B z‖ = bl ρ p z) ∧ (∀ z ∈ ball (0 : ℂ) 1, B z = 0 → ∃ g, ρ g p = z) ∧ ∀ g,
        ∀ z ∈ ball (0 : ℂ) 1, B (ρ g z) = B z := by
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set n := Nat.card (Group.Abelianization G) with hn
  have hn0 : 0 < n := Nat.card_pos
  -- roots of unity near `1`
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ c : ℂ, c ^ n = 1 → ‖1 - c‖ < ε → c = 1 := by
    have hfin : {c : ℂ | c ^ n = 1}.Finite := by
      refine (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun c hc => ?_
      simpa [Polynomial.mem_nthRoots hn0] using hc
    have h1 : ({c : ℂ | c ^ n = 1} \ {1})ᶜ ∈ 𝓝 (1 : ℂ) :=
        hfin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨ε, hε, fun c hc hc' => ?_⟩
    by_contra hc1
    exact h2 (show c ∈ ball 1 ε by rwa [mem_ball', dist_eq_norm]) ⟨hc, hc1⟩
  -- representatives
  have hsurj : Surjective (Group.Abelianization.of (G := G)) := QuotientGroup.mk'_surjective _
  let l := surjInv hsurj
  obtain ⟨m, hm1, hm⟩ : ∃ m < 1, ∀ x, ‖ρ (l x) 0‖ ≤ m := by
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => ‖ρ (l x) 0‖
    exact ⟨_, A.lt _ h00, hx₀⟩
  -- the point `p`
  obtain ⟨s, hs1, hs⟩ : ∃ s < 1, ∀ b, s < b → b < 1 → m < b ∧ 1 - b ^ 2 < ε * (b - m) := by
    have h1 : ∀ᶠ b in 𝓝 (1 : ℝ), m < b ∧ 1 - b ^ 2 < ε * (b - m) := by
      refine (eventually_gt_nhds hm1).and ?_
      have h2 : ContinuousAt (fun b : ℝ => ε * (b - m) - (1 - b ^ 2)) 1 := by fun_prop
      have h3 := h2.eventually_const_lt (u := 0) (by nlinarith [mul_pos hε (sub_pos.2 hm1)])
      filter_upwards [h3] with b hb using by linarith
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨1 - δ, by linarith, fun b hb hb' => h2 (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith)⟩
  obtain ⟨p, hp, hps⟩ := A.exists_near h00 (hne 0 h00) hs1
  rw [A.symm h00 hp] at hps
  obtain ⟨B, h1, h2, h3⟩ := A.exists_B hp (hne p hp)
  obtain ⟨χ, h4, h5⟩ := A.exists_char hp (hne p hp) h1 h2
  refine ⟨p, B, hp, h1, h2, h3, fun g z hz => ?_⟩
  obtain ⟨k1, k2⟩ := hs _ hps (A.bl_lt hp h00)
  -- the character on representatives
  let χ' := Group.Abelianization.lift χ
  have h6 : ∀ g, χ g = χ' (Group.Abelianization.of g) := fun g =>
      (Group.Abelianization.lift_apply_of χ g).symm
  have h7 : ∀ x, χ (l x) = 1 := fun x => by
    have h8 : (χ (l x) : ℂ) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, h6, ← map_pow, hn, pow_card_eq_one', map_one, Units.val_one]
    refine Units.ext (hε' _ h8 ?_)
    have h9 := A.char_near hp h2 h1 (h4 (l x)) (h5 (l x) 0 h0D)
    have h10 : ‖1 - (χ (l x) : ℂ)‖ * (bl ρ p 0 - m) ≤ ‖1 - (χ (l x) : ℂ)‖ * (bl ρ p 0 - ‖ρ (l x)
        0‖) := mul_le_mul_of_nonneg_left (by linarith [hm x]) (norm_nonneg _)
    exact lt_of_mul_lt_mul_right (h10.trans_lt (h9.trans_lt k2)) (sub_pos.2 k1).le
  have h8 : χ g = 1 := by
    rw [h6, ← surjInv_eq hsurj (Group.Abelianization.of g), ← h6]; exact h7 _
  rw [h5 g z hz, h8, Units.val_one, one_mul]

/-! ## 3. The theorem -/

/-- the action of the deck group, extended by the identity -/
noncomputable def dk {U : Type} (P : ball (0 : ℂ) 1 → U) (g : deck P)
    (z : ℂ) : ℂ := by
  classical
    exact
    if h : z ∈ ball (0 : ℂ) 1 then ((g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1) ⟨z, h⟩ : ℂ)
    else z

lemma dk_eq {U : Type} (P : ball (0 : ℂ) 1 → U) (g : deck P)
    (z : ball (0 : ℂ) 1) : dk P g z = (g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1) z := by
  classical exact dite_eq_left z.property

/-- **The deck group acts by automorphisms of the disk.** -/
lemma act_deck {U : Type} [TopologicalSpace U] [T2Space U] {P : ball (0 : ℂ) 1 → U}
    (hP : IsCoveringMap P) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf' : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) (hfP : ∀ z w, P z = P w → f z = f w) :
    Act (deck P) (dk P) :=
  by
  obtain ⟨_, _⟩ := lsc_ball (c := 0) one_pos
  have hm : ∀ g, MapsTo (dk P g) (ball 0 1) (ball 0 1) := fun g z hz => by
    rw [dk_eq P g ⟨z, hz⟩]; exact Subtype.coe_prop _
  refine
    ⟨fun g => ?_, hm, fun z hz => dk_eq P 1 ⟨z, hz⟩, fun g h z hz => ?_, fun g z hz e => ?_,
      fun p hp z hz h => ?_⟩
  · refine hol_lift isOpen_ball isOpen_ball hf hf' ?_ (hm g) hf fun z hz => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp g.val.continuous).congr fun z => (dk_eq P g z).symm
    · rw [dk_eq P g ⟨z, hz⟩]; exact hfP _ ⟨z, hz⟩ (congrFun g.property _)
  · rw [dk_eq P h ⟨z, hz⟩, dk_eq P g, dk_eq P _ ⟨z, hz⟩]; rfl
  · rw [dk_eq P g ⟨z, hz⟩] at e
    exact deck_ext hP (z := ⟨z, hz⟩) (Subtype.ext e)
  · have h1 : P ⟨z, hz⟩ ≠ P ⟨p, hp⟩ := fun e =>
      by
      obtain ⟨g, hg⟩ := exists_deck hP e.symm
      exact h g (by rw [dk_eq P g ⟨p, hp⟩, hg])
    have h2 : IsOpen (Subtype.val '' (P ⁻¹' {P ⟨p, hp⟩}ᶜ)) :=
      isOpen_ball.isOpenMap_subtypeVal _ (isOpen_compl_singleton.preimage hP.continuous)
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 h2 z ⟨⟨z, hz⟩, h1, rfl⟩
    refine ⟨r, hr, fun w hw => ?_, fun g hg => ?_⟩
    · obtain ⟨x, -, rfl⟩ := hr' hw; exact x.property
    · obtain ⟨x, hx, hx'⟩ := hr' hg
      rw [dk_eq P g ⟨p, hp⟩] at hx'
      refine hx ?_
      rw [Subtype.ext hx']; exact congrFun g.property _

/-- **No homomorphisms to `ℚ` ⟹ simply connected.** -/
theorem simply {U : Type} [TopologicalSpace U] [T2Space U] {P : ball (0 : ℂ) 1 → U}
    (hP : IsCoveringMap P) (hs : Surjective P) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf' : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0)
    {M : ℝ} (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (hfP : ∀ z w, P z = P w → f z = f w) {r : ℕ}
        (hG : HGen r U) (hN : ∀ (y : U) (φ : FundamentalGroup U y →* Multiplicative ℚ), φ = 1)
        : SimplyConnectedSpace U := by
  obtain ⟨_, _⟩ := lsc_ball (c := 0) one_pos
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hD : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
  have A := act_deck hP hf hf' hfP
  have hPd : ∀ (g : deck P) (z : ball (0 : ℂ) 1), P ((g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1) z) =
      P z := fun g z => congrFun g.property z
  obtain ⟨_, hN'⟩ := finite_ab hP hG ⟨0, h0D⟩ (hN _)
  have : Countable (deck P) := by
    have h1 : DiscreteTopology (P ⁻¹' {P ⟨0, h0D⟩}) := (hP _).discreteTopology_fiber
    have h2 : Countable (P ⁻¹' {P ⟨0, h0D⟩}) := by
      exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance
    exact Injective.countable (f := fun g : deck P => (⟨(g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1) ⟨0,
        h0D⟩, hPd g _⟩ : P ⁻¹' {P ⟨0, h0D⟩})) fun g h e => deck_ext hP (congrArg Subtype.val e)
  -- the products do not vanish
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0D)
  have hne : ∀ p, ‖p‖ < 1 → ∃ z, ‖z‖ < 1 ∧ bl (dk P) p z ≠ 0 := fun p hp => by
    have hpD := mem_ball_zero_iff.2 hp
    have hc : (0 : ℝ) < 2 * M + 1 := by linarith
    have h1 := fun z (hz : ‖z‖ < 1) => A.le_bl hp (f := fun z => ((2 * M + 1 : ℝ)
        : ℂ)⁻¹ * (f z - f p)) ((hf.sub_const _).const_mul _) (fun z hz => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hc.le,
          inv_mul_le_one₀ hc]
      exact (norm_sub_le _ _).trans (by linarith [hM z hz, hM p hpD])) (fun g => by
        rw [dk_eq P g ⟨p, hpD⟩, hfP _ ⟨p, hpD⟩ (hPd g _), sub_self, mul_zero]) hz
    by_contra! hcon
    refine hf' p hpD ?_
    have h2 : f =ᶠ[𝓝 p] fun _ => f p := by
      filter_upwards [isOpen_ball.mem_nhds hpD] with z hz
      have h3 := h1 z (mem_ball_zero_iff.1 hz)
      rw [hcon z (mem_ball_zero_iff.1 hz), norm_le_zero_iff, mul_eq_zero, inv_eq_zero,
          sub_eq_zero] at h3
      exact h3.resolve_left (by exact_mod_cast hc.ne')
    rw [h2.deriv_eq, deriv_const]
  obtain ⟨p, B, hp, h1, h2, h3, h4⟩ := A.exists_triv hne
  -- `B` is injective modulo the deck group
  have h5 : ∀ z w : ball (0 : ℂ) 1, B z = B w ↔ P z = P w := fun z w => by
    constructor
    · intro e
      obtain ⟨g, hg⟩ := A.inj hne hp h1 h2 h3 h4 (mem_ball_zero_iff.1 w.property)
          (mem_ball_zero_iff.1
          z.property) e
      rw [dk_eq P g w] at hg
      rw [← hPd g w, Subtype.ext hg]
    · intro e
      obtain ⟨g, hg⟩ := exists_deck hP e
      rw [← hg, ← dk_eq P g z, h4 g z z.property]
  have hBd : ∀ z ∈ ball (0 : ℂ) 1, deriv B z ≠ 0 := fun z hz => by
    obtain ⟨e, he, hee⟩ := hP.isLocalHomeomorph ⟨z, hz⟩
    have k1 : IsOpen (Subtype.val '' e.source) := isOpen_ball.isOpenMap_subtypeVal _ e.open_source
    refine TauCeti.deriv_ne_zero_of_injOn (h1.mono (by rintro _ ⟨x, -, rfl⟩; exact x.property))
        k1 ?_ ⟨⟨z, hz⟩, he, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg Subtype.val (e.injOn hx hy (by rw [← hee]; exact (h5 x y).1 hxy))
  -- the image
  let F : U → ℂ := fun u => B (surjInv hs u : ball (0 : ℂ) 1)
  have hF : ∀ z, F (P z) = B z := fun z => (h5 _ _).2 (surjInv_eq hs _)
  have hFi : Injective F := fun u v e => by
    have := (h5 _ _).1 e
    rwa [surjInv_eq hs, surjInv_eq hs] at this
  have hopB : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (B '' s) := fun s hs' hso => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have k := (h1.analyticAt (isOpen_ball.mem_nhds (hs' hz))).hasStrictDerivAt.map_nhds_eq (hBd z
        (hs' hz))
    rw [← k]; exact image_mem_map (hso.mem_nhds hz)
  have hq : IsQuotientMap P := hP.isLocalHomeomorph.isOpenMap.isQuotientMap hP.continuous hs
  have hFc : Continuous F := by
    rw [hq.continuous_iff]
    exact (continuousOn_iff_continuous_domRestrict.1 h1.continuousOn).congr fun z => (hF z).symm
  have hFo : IsOpenMap F := fun V hV => by
    have k : F '' V = B '' (Subtype.val '' (P ⁻¹' V)) := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨z, rfl⟩ := hs u
        exact ⟨z, ⟨z, hu, rfl⟩, (hF z).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨P z, hz, hF z⟩
    rw [k]
    exact hopB _ (by rintro _ ⟨z, -, rfl⟩; exact z.property) (isOpen_ball.isOpenMap_subtypeVal _
        (hV.preimage hP.continuous))
  have hFe : IsOpenEmbedding F := .of_continuous_injective_isOpenMap hFc hFi hFo
  have hr : range F = B '' ball 0 1 := by
    ext x; constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, Subtype.coe_prop _, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨P ⟨z, hz⟩, hF ⟨z, hz⟩⟩
  -- holomorphic functions on the image
  have hdesc : ∀ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) → (∀ g, ∀ z ∈ ball (0 : ℂ) 1,
      L (dk P g z) = L z) → ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (range F) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      l (B z) = L z := fun L hL hL' => by
    classical
    let l : ℂ → ℂ := fun x => if h : ∃ z ∈ ball (0 : ℂ) 1, B z = x then L h.choose else 0
    have k1 : ∀ z ∈ ball (0 : ℂ) 1, l (B z) = L z := fun z hz => by
      have h : ∃ w ∈ ball (0 : ℂ) 1, B w = B z := ⟨z, hz, rfl⟩
      have k2 : l (B z) = L h.choose := dite_eq_left h
      obtain ⟨g, hg⟩ := A.inj hne hp h1 h2 h3 h4 (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1
          h.choose_spec.1) h.choose_spec.2
      rw [k2, ← hg, hL' g z hz]
    refine ⟨l, ?_, k1⟩
    rw [hr]
    rintro _ ⟨z, hz, rfl⟩
    have hs1 := (h1.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
    have hs2 := hs1.to_localInverse (hBd z hz)
    have hs3 := (hs1.hasStrictFDerivAt_equiv (hBd z hz)).eventually_right_inverse
    have hs4 : hs1.localInverse B _ z (hBd z hz) (B z) = z := (hs1.hasStrictFDerivAt_equiv (hBd z
        hz)).localInverse_apply_image
    refine DifferentiableAt.differentiableWithinAt ?_
    have k3 : DifferentiableAt ℂ (fun x => L (hs1.localInverse B _ z (hBd z hz) x)) (B z) :=
      DifferentiableAt.comp (B z) (by rw [hs4]; exact hL.differentiableAt (isOpen_ball.mem_nhds
          hz)) hs2.hasDerivAt.differentiableAt
    refine k3.congr_of_eventuallyEq ?_
    have k4 : ∀ᶠ x in 𝓝 (B z), hs1.localInverse B _ z (hBd z hz) x ∈ ball (0 : ℂ) 1 :=
        hs2.hasDerivAt.continuousAt.eventually (by rw [hs4]; exact isOpen_ball.mem_nhds hz)
    filter_upwards [hs3, k4] with x hx hx'
    rw [← k1 _ hx']; exact congrArg l hx.symm
  -- square roots
  have hsq : TauCeti.HasHolomorphicSquareRoots (range F) := ⟨fun g hg hg0 => by
    have hBm : MapsTo B (ball 0 1) (range F) := fun z hz => by rw [hr]; exact ⟨z, hz, rfl⟩
    have k0 : ∀ z ∈ ball (0 : ℂ) 1, g (B z) ≠ 0 := fun z hz e => hg0 ⟨B z, hBm hz, e⟩
    obtain ⟨L, hL, hL'⟩ : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
        exp (L z) = g (B z) := by
      have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := ‹SimplyConnectedSpace (ball (0 : ℂ) 1)›
      obtain ⟨L, hL, hL'⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
          (hg.comp h1 hBm) (by rintro ⟨z, hz, e⟩; exact k0 z hz e)
      exact ⟨L, hL, fun z hz => hL' hz⟩
    -- the periods
    have k1 : ∀ d : deck P, ∃ n : ℤ, ∀ z ∈ ball (0 : ℂ) 1, L (dk P d z) = L z + n * (2 * π * I) :=
        fun d => by
      have q1 : ∀ z ∈ ball (0 : ℂ) 1, ∃ n : ℤ, L (dk P d z) = L z + n * (2 * π * I) := fun z hz =>
        exp_eq_exp_iff_exists_int.1 (by rw [hL' _ (A.maps d hz), hL' z hz, h4 d z hz])
      have q2 : DifferentiableOn ℂ (fun z => L (dk P d z) - L z) (ball 0 1) := (hL.comp (A.diff d)
          (A.maps d)).sub hL
      obtain ⟨n, hn⟩ := q1 0 h0D
      refine ⟨n, fun z hz => ?_⟩
      have q3 : (fun z => L (dk P d z) - L z) '' ball 0 1 ⊆ range fun n : ℤ => (n : ℂ)
          * (2 * π * I) := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨k, hk⟩ := q1 w hw
        exact ⟨k, by simp only [hk, add_sub_cancel_left]⟩
      have q4 : (range fun n : ℤ => (n : ℂ) * (2 * π * I)).Countable := countable_range _
      have q5 := (q4.mono q3).isTotallyDisconnected _ subset_rfl (hD.image _ q2.continuousOn)
          (mem_image_of_mem _ hz) (mem_image_of_mem _ h0D)
      simp only [hn, add_sub_cancel_left] at q5
      rw [← q5]; ring
    choose n hn using k1
    let φ : deck P →* Multiplicative ℚ := MonoidHom.mk' (fun d => Multiplicative.ofAdd (n d : ℚ))
        fun d e => by
      have k2 := hn (d * e) 0 h0D
      rw [A.mul d e 0 h0D, hn d _ (A.maps e h0D), hn e 0 h0D, add_assoc, add_right_inj, ← add_mul]
          at k2
      have k3 := mul_right_cancel₀ two_pi_I_ne_zero k2
      rw [← ofAdd_add]; congr 1
      have k4 : n (d * e) = n d + n e := by rw [add_comm]; exact_mod_cast k3.symm
      rw [k4, Int.cast_add]
    have k2 : ∀ d, n d = 0 := fun d => by
      have k3 : (n d : ℚ) = 0 := DFunLike.congr_fun (hN' φ) d
      exact_mod_cast k3
    obtain ⟨l, hl, hl'⟩ := hdesc L hL fun d z hz => by rw [hn d z hz, k2 d, Int.cast_zero,
        zero_mul, add_zero]
    refine ⟨fun x => exp (l x / 2), (hl.div_const 2).cexp, fun x hx => ?_⟩
    rw [hr] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    change exp (l (B z) / 2) ^ 2 = g (B z)
    rw [hl' z hz, ← hL' z hz, ← exp_natCast_mul]; congr 1; push_cast; ring⟩
  have hsc := hsq.isSimplyConnected hFe.isOpen_range ⟨range_nonempty_iff_nonempty.2 ⟨P ⟨0, h0D⟩⟩,
      by rw [hr]; exact hD.image _ h1.continuousOn⟩
  have : SimplyConnectedSpace (range F) := hsc
  exact hFe.isEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

end MLC.Sf
