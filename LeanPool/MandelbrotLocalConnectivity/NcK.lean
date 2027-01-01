/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcJ

/-! # Lifts of strips under `𝐟^t`

`notes-review/AL-blueprint-B.md`, package T12, first part: the notions of (S1)-(S4) in time `t`
(`Lf`, `Bot`, `Tm`, `PcF`, `AtStar`, `Leaf`), `liftUnique` (S3), `liftCount` (S4), `AtStar.eqv`,
and the arc of a path between two flowers (`piece_arc`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.CanonProof
open MLC.CoverFacts (convex_S)

noncomputable section

/-! ## 1. Lifts of a strip -/

/-- a lift of the strip `P` under `F` (`= 𝐟^t`) -/
def Lf (F P : ℂ → ℂ) (U' : Set ℂ) (h : ℝ) (χ : ℂ → ℂ) : Prop :=
  ContinuousOn χ (S h) ∧ MapsTo χ (S h) U' ∧ ∀ z ∈ S h, F (χ z) = P z
/-- `χ` starts on the island `Q` of time `t` -/
def Bot (Q : Set ℂ) (χ : ℂ → ℂ) (h : ℝ) : Prop :=
  ∀ O, IsOpen O → Q ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → χ z ∈ O

/-- **(S3)** a lift is determined by the image of one point of the strip -/
theorem liftUnique {F P : ℂ → ℂ} {U' Y : Set ℂ} {h : ℝ} (hU : IsOpen U')
    (hF : DifferentiableOn ℂ F U') (hd : ∀ z ∈ U', F z ∈ Y → deriv F z ≠ 0)
    (hP : MapsTo P (S h) Y) {χ χ' : ℂ → ℂ} (H : Lf F P U' h χ) (H' : Lf F P U' h χ') {x : ℂ}
    (hx : x ∈ S h) (e : χ x = χ' x) : EqOn χ χ' (S h) :=
  MLC.ArmLoop.lift_eq (convex_S h).isPreconnected H.1 H'.1
    (fun z hz => by
      have h1 := H.2.1 hz
      have h2 :=
        (hF.analyticAt (hU.mem_nhds h1)).hasStrictDerivAt.hasStrictFDerivAt_equiv
          (hd _ h1 (by rw [H.2.2 z hz]; exact hP hz))
      exact
        ⟨_, (h2.toOpenPartialHomeomorph F).open_source,
          h2.mem_toOpenPartialHomeomorph_source, (h2.toOpenPartialHomeomorph F).injOn⟩)
    (fun z hz => by rw [H.2.2 z hz, H'.2.2 z hz]) hx e

/-- **(S4)** at most `d` lifts start on an island on which `F` is at most `d` to one -/
theorem liftCount {F P : ℂ → ℂ} {U' Y Q O : Set ℂ} {h : ℝ} (hh : 0 < h) (hU : IsOpen U')
    (hF : DifferentiableOn ℂ F U') (hd : ∀ z ∈ U', F z ∈ Y → deriv F z ≠ 0)
    (hP : MapsTo P (S h) Y) (hQ : Q ⊆ O) (hO : IsOpen O) {d : ℕ}
    (hc : ∀ w, {z ∈ O | F z = w}.encard ≤ d) {x : ℂ} (hx : x ∈ S h) :
    {y | ∃ χ, Lf F P U' h χ ∧ Bot Q χ h ∧ χ x = y}.encard ≤ d :=
  by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨T, h1, h2⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have hT : T.Finite := finite_of_encard_eq_coe (k := d + 1) (by rw [h2]; norm_cast)
  have h1' : ∀ y ∈ T, ∃ χ, Lf F P U' h χ ∧ Bot Q χ h ∧ χ x = y := fun y hy => h1 hy
  choose! χ k1 k2 k3 using h1'
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ T, ∀ z ∈ S h, z.im < ε → χ y z ∈ O :=
    hT.eventually_all.2 fun y hy =>
      by
      obtain ⟨ε, e1, e2⟩ := k2 y hy O hO hQ
      filter_upwards [Ioo_mem_nhdsGT e1] with η hη z hz h using e2 z hz (h.trans hη.2)
  obtain ⟨ε, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  obtain ⟨b, b1, b2⟩ := exists_low hh h5
  have h6 : InjOn (fun y => χ y b) T := fun y hy y' hy' e => by
    rw [← k3 y hy, ← k3 y' hy']
    exact liftUnique hU hF hd hP (k1 y hy) (k1 y' hy') b1 e hx
  have h7 :=
    (encard_le_encard_of_injOn (t := {z ∈ O | F z = P b})
          (fun y hy => ⟨h4 y hy b b1 b2, (k1 y hy).2.2 b b1⟩) h6).trans
      (hc _)
  rw [h2] at h7
  exact absurd h7 (not_le.2 (by exact_mod_cast Nat.lt_succ_self d))

/-! ## 2. Time `t` -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ)
  (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z : Set ℂ)

/--
**time `t`**: `F = 𝐟^t : U' → U` read in the plane of the polynomial; `Θ'` is the marking of `U' =
𝕌^t`
-/
structure Tm (t : ℕ) (U U' : Set ℂ) (C : ZMod p → Set ℂ) (Θ Θ' F : ℂ → ℂ) : Prop where
  m : Mrk K U C Θ
  opn' : IsOpen U'
  cont : ContinuousOn Θ' U'
  inj : InjOn Θ' U'
  opn : ∀ O ⊆ U', IsOpen O → IsOpen (Θ' '' O)
  holo : DifferentiableOn ℂ F U'
  semi : ∀ z ∈ U', (f c)^[t] (Θ' z) = Θ (F z)
  cov : ∃ hm : MapsTo F (U' \ F ⁻¹' ⋃ j, C j) (U \ ⋃ j, C j), IsCoveringMap hm.restrict

/-- a piece of `γ` at time `t`: between two consecutive hits of `F⁻¹(C)` -/
def PcF (F : ℂ → ℂ) (C : ZMod p → Set ℂ) (γ : ℝ → ℂ) (s u : ℝ) : Prop :=
  0 ≤ s ∧
    s < u ∧
      u ≤ 1 ∧
        (∃ i, F (γ s) ∈ C i) ∧ (∃ i, F (γ u) ∈ C i) ∧ ∀ v ∈ Ioo s u, ∀ i, F (γ v) ∉ C i

/--
**the piece `(s, u)` is in the star `y`, with image arc `e`**: the lift `χ` of the strip of `e`
that contains the piece has the star point `y`
-/
def AtStar {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (U' : Set ℂ) (Θ F : ℂ → ℂ) (γ : ℝ → ℂ)
    (s u : ℝ) (e : CanonProof.Arc P h) (y : ℂ) : Prop :=
  ∃ (g κ : ℝ → ℂ) (χ : ℂ → ℂ),
    ContinuousOn g (Ioo 0 1) ∧
      MapsTo g (Ioo 0 1) (S (h e.e)) ∧
        Tendsto (fun v => (g v).im) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun v => (e.T (g v)).im) (𝓝[<] 1) (𝓝 0) ∧
            StarPath r Z Θ e (Θ (F y)) κ ∧
              Lf F (P e.e) U' (h e.e) χ ∧
                (∀ v ∈ Ioo (0 : ℝ) 1, χ (g v) = γ (s + v * (u - s))) ∧ χ (κ (1 / 2)) = y

/--
a good leaf at time `t`: a curve from the flower `j` to the flower `j'` off `C`, whose pieces have
aligned image classes
-/
structure Leaf (t : ℕ) (U' : Set ℂ) (C : ZMod p → Set ℂ) (Θ Θ' F : ℂ → ℂ) (γ : ℝ → ℂ)
    (j j' : ZMod p) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  maps : MapsTo γ (Icc 0 1) U'
  crv : ∃ k k', fl k = j ∧ fl k' = j' ∧ Crv K a k k' fun v => Θ' (γ v)
  cusp : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i, (f c)^[t] (Θ' (γ v)) ≠ a i
  piece :
    ∀ s u,
      PcF F C γ s u → ∃ τ, InC r K a θ (fun v => Θ (F (γ (s + v * (u - s))))) τ ∧ Okay τ

/-- the return map at `z` fixes the rays before the time `p` -/
def Outer (p : ℕ) (z : ℂ) : Prop :=
  ∃ n, 0 < n ∧ n < p ∧ n ∣ p ∧ (f c)^[n] z = z ∧ ∀ x, Ld r x z → ∃ m : ℤ, 2 ^ n * x = x + m
end

variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U U' : Set ℂ} {C : ZMod p → Set ℂ}
  {Θ Θ' F : ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t : ℕ}

omit [NeZero p] [NeZero q] in
/--
**`AtStarEqv`**: the star of a piece does not change if the arc is replaced by an equivalent one
-/
theorem AtStar.eqv {e e' : CanonProof.Arc P h}
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) (E : e.Eqv e')
    {γ : ℝ → ℂ} {s u : ℝ} {y : ℂ} (H : AtStar r Z U' Θ F γ s u e y) :
    AtStar r Z U' Θ F γ s u e' y :=
  by
  obtain ⟨i, j, T, T', L, Nt⟩ := e
  obtain ⟨i', j', V, V', L', Nt'⟩ := e'
  obtain ⟨h1, h2, n, m, hnm⟩ := E
  obtain rfl : i = i' := h1
  obtain rfl : j = j' := h2
  change ∀ z ∈ S (h i), V (z + n) = T z + m at hnm
  obtain ⟨g, κ, χ, g1, g2, g3, g4, X, ⟨c1, c2, c3⟩, x1, x2⟩ := H
  have per : ∀ n : ℤ, ∀ z ∈ S (h i), P i (z + n) = P i z := fun n z hz =>
    by
    have key : ∀ k : ℕ, ∀ z ∈ S (h i), P i (z + k) = P i z := fun k => by
      induction k with
      | zero => intro z _; simp
      | succ k ih =>
        intro z hz
        push_cast
        rw [← add_assoc, (hA i).period _ (by exact_mod_cast add_mem hz k), ih z hz]
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact_mod_cast key k z hz
    · have := key k _ (add_mem hz (-(k : ℤ)))
      rw [← this]; push_cast; rw [neg_add_cancel_right]
  have im1 : ∀ (z : ℂ) (n : ℤ), (z + n).im = z.im := fun z n => by simp
  have sub_mem : ∀ z ∈ S (h i), z - n ∈ S (h i) :=
    fun z hz => by have := add_mem hz (-n); push_cast at this; rwa [← sub_eq_add_neg] at this
  refine
    ⟨fun v => g v + n, fun v => κ v + n, fun z => χ (z - n), g1.add continuousOn_const,
      fun v hv => add_mem (g2 hv) n, by simpa only [im1] using g3, ?_,
      ⟨X.cont.add continuousOn_const, fun v hv => add_mem (X.maps hv) n, by
        simpa only [im1] using X.low, ?_, ?_, fun v hv hne => ?_⟩,
      ⟨c1.comp (by fun_prop) sub_mem, fun z hz => c2 (sub_mem z hz), fun z hz => ?_⟩,
      fun v hv => by simpa using x1 v hv, by simpa using x2⟩
  · refine g4.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with v hv
    rw [hnm _ (g2 hv), im1]
  · refine X.up.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with v hv
    rw [hnm _ (X.maps hv), im1]
  · change Θ (P i (κ (1 / 2) + n)) = _
    rw [per n _ (X.maps half_mem)]; exact X.mid
  · change
      ∀ y ∈ Z, Θ (P i (κ v + n)) ≠ y ∧ ∀ x u, Ld r x y → 0 < u → Θ (P i (κ v + n)) ≠ r x u
    rw [per n _ (X.maps hv)]; exact X.off v hv hne
  · change F (χ (z - n)) = P i z
    rw [c3 _ (sub_mem z hz)]
    have := per n _ (sub_mem z hz)
    rwa [sub_add_cancel, eq_comm] at this

/-! ## 3. Lifts to time `t` -/
section
variable (T : Tm c K t U U' C Θ Θ' F)
include T

omit [NeZero q] in
lemma Tm.lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {φ : X → ℂ} (hφ : Continuous φ)
    (hm : ∀ x, φ x ∈ U \ ⋃ j, C j) {x₀ : X} {e₀ : ℂ} (he : e₀ ∈ U') (h0 : F e₀ = φ x₀) :
    ∃ χ : X → ℂ, Continuous χ ∧ χ x₀ = e₀ ∧ ∀ x, χ x ∈ U' ∧ F (χ x) = φ x :=
  by
  obtain ⟨hF, hc⟩ := T.cov
  have h1 : e₀ ∈ U' \ F ⁻¹' ⋃ j, C j := ⟨he, fun h => (hm x₀).2 (h0 ▸ h)⟩
  obtain ⟨χ, ⟨c1, c2⟩, -⟩ :=
    hc.existsUnique_continuousMap_lifts
      (⟨fun x => ⟨φ x, hm x⟩, by fun_prop⟩ : C(X, (U \ ⋃ j, C j : Set ℂ))) x₀ ⟨e₀, h1⟩
      (Subtype.ext h0)
  exact
    ⟨fun x => χ x, by fun_prop, congrArg Subtype.val c1, fun x =>
      ⟨(χ x).property.1, congrArg Subtype.val (congrFun c2 x)⟩⟩

omit [NeZero q] in
lemma Tm.uniq {X : Type*} [TopologicalSpace X] {A : Set X} (hs : IsPreconnected A)
    {g g' : X → ℂ} (h1 : ContinuousOn g A) (h2 : ContinuousOn g' A) (m1 : MapsTo g A U')
    (m2 : MapsTo g' A U') (hC : ∀ x ∈ A, F (g x) ∉ ⋃ j, C j)
    (he : ∀ x ∈ A, F (g x) = F (g' x)) {x₀ : X} (hx : x₀ ∈ A) (h0 : g x₀ = g' x₀) :
    EqOn g g' A := by
  obtain ⟨hF, hc⟩ := T.cov
  have hs' := isPreconnected_iff_preconnectedSpace.1 hs
  have c1 := continuousOn_iff_continuous_domRestrict.1 h1
  have c2 := continuousOn_iff_continuous_domRestrict.1 h2
  have :=
    hc.eq_of_comp_eq (g₁ := fun x : A => ⟨g x, m1 x.property, hC x x.property⟩) (g₂ := fun x : A =>
      ⟨g' x, m2 x.property,
          fun h => hC x x.property (by rw [he x x.property]; exact h)⟩) (c1.subtype_mk _)
      (c2.subtype_mk _) (funext fun x => Subtype.ext (he x x.property)) ⟨x₀, hx⟩ (Subtype.ext h0)
  exact fun x hx => congrArg Subtype.val (congrFun this ⟨x, hx⟩)

omit [NeZero q] in
lemma Tm.lift_strip (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j))
    {j : ZMod p} {x₀ e₀ : ℂ} (hx : x₀ ∈ S (h j)) (he : e₀ ∈ U') (h0 : F e₀ = P j x₀) :
    ∃ χ, Lf F (P j) U' (h j) χ ∧ χ x₀ = e₀ := by
  classical
  have := (convex_S (h j)).contractibleSpace ⟨_, hx⟩
  have := (convex_S (h j)).locallyPathConnectedSpace
  obtain ⟨χ, c1, c2, c3⟩ :=
    T.lift (φ := fun x : S (h j) => P j x)
      (continuousOn_iff_continuous_domRestrict.1 (hA j).holo.continuousOn)
      (fun x => (hA j).cover.1 x.property) (x₀ := ⟨x₀, hx⟩) he h0
  refine
    ⟨fun z => if hz : z ∈ S (h j) then χ ⟨z, hz⟩ else 0,
      ⟨?_, fun z hz => ?_, fun z hz => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert c1 using 1
    funext w; simp [domRestrict]
  · simp only [hz, dite_true]; exact (c3 _).1
  · simp only [hz, dite_true]; exact (c3 _).2
  · simp only [hx, dite_true]; exact c2
end

/-! ## 4. The arc of a path between two flowers -/
section
variable (M : Mrk K U C Θ) (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j))
include M hA

omit [NeZero q] in
/-- a path that comes from the flower `j` has a lift that comes from the lower line -/
lemma lift_low {j : ZMod p} {β : ℝ → ℂ} (b1 : ContinuousOn β (Icc 0 1)) (b2 : β 0 ∈ C j)
    (b3 : ∀ v ∈ Ioo (0 : ℝ) 1, β v ∈ U \ ⋃ i, C i) :
    ∃ g : ℝ → ℂ,
      ContinuousOn g (Ioo 0 1) ∧
        (∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h j) ∧ P j (g v) = β v) ∧
          Tendsto (fun v => (g v).im) (𝓝[>] 0) (𝓝 0) :=
  by
  have hU : ∀ z ∈ S (h j), P j z ∈ U := fun z hz => (strip_maps hA j hz).1
  have hp := (hA j).pos
  have col :
    ∀ η > 0,
      ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioo (0 : ℝ) 1 ∧ ∃ z ∈ S (h j / 2), z.im < η ∧ P j z = β v :=
    fun η hη => by
    have h0 := lt_min hη (show 0 < h j / 4 by linarith)
    have hO := (hA j).collar.nhd _ h0 ((min_le_right _ _).trans_lt (by linarith))
    have h1 : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := (b1 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
          rw [nhdsWithin_Icc_eq_nhdsGE one_pos]
          exact nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [h1.eventually (hO.mem_nhds (Or.inl b2)), Ioo_mem_nhdsGT one_pos] with v
      h2 h3
    rcases h2 with h2 | ⟨z, hz, e⟩
    · exact absurd (mem_iUnion.2 ⟨j, h2⟩) (b3 v h3).2
    · exact
        ⟨h3, z, ⟨hz.1, hz.2.trans_le ((min_le_right _ _).trans (by linarith))⟩,
          hz.2.trans_le (min_le_left _ _), e⟩
  obtain ⟨u, u1, u2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (col 1 one_pos)
  have u1 : (0 : ℝ) < u := u1
  have hsub : Ioc 0 (u / 2) ⊆ Ioo 0 u := fun v hv => ⟨hv.1, by linarith [hv.2]⟩
  have hv₀ : u / 2 ∈ Ioc 0 (u / 2) := ⟨by linarith, le_rfl⟩
  obtain ⟨h01, z₀, z1, z2, z3⟩ :=
    u2
      (hsub hv₀)
        -- the lift
  have hcv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have := hcv.contractibleSpace ⟨_, h01⟩
  have := hcv.locallyPathConnectedSpace
  have hc : Continuous fun v : Ioo (0 : ℝ) 1 => Θ (β v) :=
    continuousOn_iff_continuous_domRestrict.1
      (M.cont.comp (b1.mono Ioo_subset_Icc_self) fun v hv => (b3 v hv).1)
  obtain ⟨G, f1, f2, f3⟩ :=
    (strip_cvr M hA j).lift hc
      (fun v hc => by obtain ⟨i, hi⟩ := mem_iUnion.1 hc; exact M.off (b3 v v.property) i hi) (a₀ :=
      ⟨u / 2, h01⟩) (e₀ := ⟨z₀, half_sub hp z1⟩) (congrArg Θ z3)
  classical
  let g : ℝ → ℂ := fun v => if h : v ∈ Ioo (0 : ℝ) 1 then G ⟨v, h⟩ else 0
  have g1 : ContinuousOn g (Ioo 0 1) :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp f1 using 1
    funext w; exact dite_eq_left w.property
  have g2 : ∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h j) ∧ P j (g v) = β v := fun v hv => by
    simp only [g, hv, dite_true];
    exact ⟨(G _).property, M.inj (hU _ (G _).property) (b3 v hv).1 (f3 ⟨v, hv⟩)⟩
  have g0 : g (u / 2) = z₀ := by simp only [g, h01, dite_true, f2]
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  have hin : ∀ v ∈ Ioc 0 (u / 2), v ∈ Ioo (0 : ℝ) 1 := fun v hv => (u2 (hsub hv)).1
  have hst :=
    stay Sy (e := some j) (α := g) (C := Ioc 0 (u / 2)) isPreconnected_Ioc (g1.mono hin)
      (fun v hv => (g2 v (hin v hv)).1)
      (fun v hv => by
        obtain ⟨-, z, z4, -, z5⟩ := u2 (hsub hv)
        exact ⟨some j, z, z4, z5.trans (g2 v (hin v hv)).2.symm⟩)
      hv₀ (by rw [g0]; exact z1)
  refine ⟨g, g1, g2, ?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [col η hη, Ioc_mem_nhdsGT hv₀.1] with v ⟨hv, z, z4, z5, z6⟩ hv'
  obtain ⟨n, hn⟩ := (hA j).collar.inj z z4 (g v) (hst v hv') (z6.trans (g2 v hv).2.symm)
  have h2 : (g v).im = z.im := by rw [hn]; simp
  rw [Real.dist_eq, sub_zero, h2, abs_of_pos z4.1]; exact z5

omit [NeZero q] in
/--
**the arc of a path between two flowers**, or a lift from the lower line to the lower line
-/
theorem piece_arc {i i' : ZMod p} {δ : ℝ → ℂ} (d1 : ContinuousOn δ (Icc 0 1))
    (d2 : δ 0 ∈ C i) (d3 : δ 1 ∈ C i') (d4 : ∀ v ∈ Ioo (0 : ℝ) 1, δ v ∈ U \ ⋃ i, C i) :
    (∃ g : ℝ → ℂ,
        ContinuousOn g (Ioo 0 1) ∧
          (∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h i) ∧ P i (g v) = δ v) ∧
            Tendsto (fun v => (g v).im) (𝓝[>] 0) (𝓝 0) ∧
              Tendsto (fun v => (g v).im) (𝓝[<] 1) (𝓝 0)) ∨
      ∃ e : CanonProof.Arc P h, e.Joins δ :=
  by
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys M hA
  obtain ⟨g, g1, g2, g3⟩ := lift_low M hA d1 d2 d4
  obtain ⟨k, k1, k2, k3⟩ :=
    lift_low M hA (β := fun v => δ (1 - v))
      (d1.comp (by fun_prop) fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩)
      (by rw [sub_zero]; exact d3) fun v hv => d4 _ (one_sub_mem hv)
  have k2' : ∀ v ∈ Ioo (0 : ℝ) 1, k (1 - v) ∈ S (h i') ∧ P i' (k (1 - v)) = δ v :=
    fun v hv => by have := k2 _ (one_sub_mem hv); rwa [sub_sub_cancel] at this
  obtain ⟨T, T', L, hT⟩ :=
    (Sy.af (some i)).exists_lift (Sy.af (some i')) (g2 _ half_mem).1 (k2' _ half_mem).1
      ((g2 _ half_mem).2.trans (k2' _ half_mem).2.symm)
  have L' : Lift (P i) (P i') (h i) (h i') T T' := L
  have e1 : ∀ v ∈ Ioo (0 : ℝ) 1, T (g v) = k (1 - v) :=
    (Sy.af (some i')).uniq isPreconnected_Ioo
      (L'.d.continuousOn.comp g1 fun v hv => (g2 v hv).1)
      (k1.comp (by fun_prop) fun v hv => one_sub_mem hv) (fun v hv => L'.m (g2 v hv).1)
      (fun v hv => (L'.c _ (g2 v hv).1).trans ((g2 v hv).2.trans (k2' v hv).2.symm))
      half_mem hT
  have k4 : Tendsto (fun v => (T (g v)).im) (𝓝[<] 1) (𝓝 0) :=
    (k3.comp tends_sub').congr'
      (by
        filter_upwards [Ioo_mem_nhdsLT one_pos] with v hv using congrArg im (e1 v hv).symm)
  rcases Sy.dich L with nt | ⟨-, n, hn⟩
  · exact Or.inr ⟨⟨i, i', T, T', L', nt⟩, g, g1, g2, g3, k4⟩
  · refine Or.inl ⟨g, g1, g2, g3, k4.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT one_pos] with v hv
    rw [hn _ (g2 v hv).1]; simp

/-- **an aligned arc goes from one flower to another one** -/
theorem okay_ne (N : Nest c r p q K a θ Z) {e : CanonProof.Arc P h} {γ : ℝ → ℂ} {σ : Cl p q}
    (hJ : e.Joins γ) (hγU : MapsTo γ (Icc 0 1) U) (hσ : InC r K a θ (fun t => Θ (γ t)) σ)
    (ho : Okay σ) : e.e ≠ e.f :=
  by
  choose s hs using fun j => Ga.fl_surj (p := p) (q := q) j
  obtain ⟨k1, k2⟩ := joins_flw M hA hJ hγU hσ
  obtain ⟨g, g1, g2, g3, g4⟩ := hJ
  obtain ⟨m, n, hmn⟩ := ho s hs
  rw [k1, k2] at hmn
  obtain ⟨i, j, T, T', L, nt⟩ := e
  rintro (rfl : i = j)
  change ∀ v ∈ Ioo (0 : ℝ) 1, g v ∈ S (h i) ∧ P i (g v) = γ v at g2
  change proj s σ.w = FreeGroup.of i ^ m * FreeGroup.of i ^ n at hmn
  change Tendsto (fun v => (T (g v)).im) (𝓝[<] 1) (𝓝 0) at g4
  have hp := (hA i).pos
  obtain ⟨W, hW⟩ := strip_rdr M hA N.toNestP i
  obtain ⟨V, v1, v2, v3⟩ := word_ends N hσ
  obtain ⟨b, hb⟩ :=
    readerU isPreconnected_Ioo (v1.mono Ioo_subset_Icc_self)
      ((hW.comp g1 fun t ht => (g2 t ht).1).congr
        (fun t ht => by change Θ (γ t) = Θ (P i (g t)); rw [(g2 t ht).2]) fun _ _ => rfl)
  obtain ⟨ε, e1, e2⟩ := lw_low N M hA hs hW
  obtain ⟨t, h1, h2, h3⟩ :=
    ((g3.eventually_lt_const e1).and
        ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and
          v2)).exists
  obtain ⟨t', h4, h5, h6⟩ :=
    ((g4.eventually_lt_const (lt_min e1 (show 0 < h i / 2 by linarith))).and
        ((show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos).and
          v3)).exists
  have hx := (g2 t' h5).1
  have l1 : Lw s W i (h i) (g t') :=
    (e2 _ (g2 t h2).1 h1).of_rl
      ⟨m + n, by
        rw [show W (g t) = b * V t from hb t h2, show W (g t') = b * V t' from hb t' h5, h3,
          h6, mul_one, map_mul, hmn, zpow_add]⟩
  obtain ⟨k, hk⟩ :=
    lw_eq N M hA hs hW (L.m hx) hx (e2 _ (L.m hx) (h4.trans_le (min_le_left _ _))) l1
      (by rw [L.c _ hx])
  have h7 : (g t').im = (T (g t')).im := by have := congrArg im hk; simpa using this
  exact
    nt _ ⟨hx.1, by rw [h7]; exact h4.trans_le (min_le_right _ _)⟩
      ⟨(L.m hx).1, h4.trans_le (min_le_right _ _)⟩
end
end
end MLC.Nc
