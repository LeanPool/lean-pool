/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReP
public import LeanPool.MandelbrotLocalConnectivity.ReO

/-! # The end of Part B, XVII: the maps for the depths `J`, with one constant

`exists_psi`: for each depth `J` a homeomorphism of the plane with a constant that does not depend
on `J`, that is the Böttcher conjugacy for potential `≥ δ₀`, maps `pt c κ` to `pt c' κ` and `E J
κ` to `E' J κ` up to homotopy, for `κ ≤ n (l * J + 1)`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd MLC.Gehr
open MLC.Btt (Rb)

variable {c c' : ℂ} {n : ℕ → ℕ} {l b : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}

/-- the map for the bushes of depth `j`; inside the bushes it is `w ↦ w` -/
structure Lv (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀) (K : ℝ) (j : ℕ)
    (Ψ : ℂ ≃ₜ ℂ) : Prop where
  co : ∀ i < n (l * j), ∀ z, ‖S.χ j i z‖ ≤ 1 → Ψ z = (S'.χ j i).symm (S.χ j i z)
  loc : Loc (Zz S j) Ψ K
  far : ∀ θ u, δ₀ ≤ u → Ψ (Rb c θ u) = Rb c' θ u
  cls : ∀ κ ∈ Icc 1 (n (l * j + 1)), Lnd (Orb c')ᶜ (Ψ ∘ nu S j κ) (nu S' j κ)

section
variable (hc : c ∈ M) (hc' : c' ∈ M) (S : Side c n l Q r Λ R C δ₀)
  (S' : Side c' n l Q r Λ R C δ₀) (hQ : Q.Ok n l b δ₀) (hr : 1 < r) (hΛ : r ≤ Λ)

include hQ hr hΛ in
lemma nst_mid (j : ℕ) :
    Nst (A := Fin (n (l * j))) (M := Fin (n (l * (j + 1))))
      (fun m => ⟨m.val % n (l * j), Nat.mod_lt _ (hQ.pos _)⟩) r Λ (fun a => S.χ j a) fun m =>
      S.χ (j + 1) m :=
  ⟨hr, hΛ, fun a b e z hz => S.sib j a a.isLt b b.isLt (fun h => e (Fin.ext h)) z hz,
    fun a b e z hz => S.sib (j + 1) a a.isLt b b.isLt (fun h => e (Fin.ext h)) z hz, fun m z hz =>
    S.nest j m m.isLt z hz⟩

include hQ hr hΛ in
lemma nst_last (j : ℕ) :
    Nst (A := Fin (n (l * j))) (M := { κ : ℕ // κ ∈ Icc 1 (n (l * j + 1)) })
      (fun m => ⟨m.val % n (l * j), Nat.mod_lt _ (hQ.pos _)⟩) r Λ (fun a => S.χ j a) fun m =>
      rd (pt c m) (S.ρ j m) (S.ρ_pos j m m.property).ne' :=
  by
  have r0 : 0 < r := by linarith
  refine
    ⟨hr, hΛ, fun a b e z hz => S.sib j a a.isLt b b.isLt (fun h => e (Fin.ext h)) z hz,
      fun a b e z hz => ?_, fun m z hz => ?_⟩
  · rw [rd_norm _ (S.ρ_pos j a a.property), div_lt_iff₀ (S.ρ_pos j a a.property)] at hz
    rw [rd_norm _ (S.ρ_pos j b b.property), le_div_iff₀ (S.ρ_pos j b b.property)]
    exact S.ρ_sib j a a.property b b.property (fun h => e (Subtype.ext h)) z hz
  · rw [rd_norm _ (S.ρ_pos j m m.property), div_lt_iff₀ (S.ρ_pos j m m.property)] at hz
    exact S.ρ_nest j m m.property z hz

lemma op_mid (hp : ∀ j, 0 < n (l * j)) (j : ℕ) (a : Fin (n (l * j))) :
    Op (A := Fin (n (l * j))) (M := Fin (n (l * (j + 1))))
        (fun m => ⟨m.val % n (l * j), Nat.mod_lt _ (hp _)⟩) r Λ (fun a => S.χ j a)
        (fun m => S.χ (j + 1) m) a =
      Om S j a :=
  by
  ext z
  exact
    and_congr_right fun _ =>
      ⟨fun h i' h1 h2 => h ⟨i', h1⟩ (Fin.ext h2), fun h m hm =>
        h m m.isLt (congrArg Fin.val hm)⟩

lemma op_last (hp : ∀ j, 0 < n (l * j)) (r0 : 0 < r) (j : ℕ) (a : Fin (n (l * j))) :
    Op (A := Fin (n (l * j))) (M := { κ : ℕ // κ ∈ Icc 1 (n (l * j + 1)) })
        (fun m => ⟨m.val % n (l * j), Nat.mod_lt _ (hp _)⟩) r Λ (fun a => S.χ j a)
        (fun m => rd (pt c m) (S.ρ j m) (S.ρ_pos j m m.property).ne') a =
      Ol S j a :=
  by
  ext z
  have e :
    ∀ m : { κ : ℕ // κ ∈ Icc 1 (n (l * j + 1)) },
      1 / r < ‖rd (pt c m) (S.ρ j m) (S.ρ_pos j m m.property).ne' z‖ ↔
        S.ρ j m / r < ‖z - pt c m‖ :=
    fun m => by
    rw [rd_norm _ (S.ρ_pos j m m.property), div_lt_div_iff₀ r0 (S.ρ_pos j m m.property),
        div_lt_iff₀ r0,
      one_mul]
  exact
    and_congr_right fun _ =>
      ⟨fun h κ h1 h2 => (e ⟨κ, h1⟩).1 (h ⟨κ, h1⟩ (Fin.ext h2)), fun h m hm =>
        (e m).2 (h m m.property (congrArg Fin.val hm))⟩

/-- on the rings `w ↦ w` is conformal -/
lemma ring_mqc {χ χ' : ℂ ≃ₜ ℂ} {q r : ℝ}
    (h : DifferentiableOn ℂ χ {z | q < Λ * ‖χ z‖ ∧ ‖χ z‖ < r})
    (h' : DifferentiableOn ℂ χ' {z | q < Λ * ‖χ' z‖ ∧ ‖χ' z‖ < r}) :
    MQc {z | q < Λ * ‖χ z‖ ∧ ‖χ z‖ < r} (fun z => χ'.symm (χ z)) 2 :=
  by
  have o : ∀ χ : ℂ ≃ₜ ℂ, IsOpen {z | q < Λ * ‖χ z‖ ∧ ‖χ z‖ < r} := fun χ =>
    (isOpen_lt continuous_const (continuous_const.mul χ.continuous.norm)).inter
      (isOpen_lt χ.continuous.norm continuous_const)
  refine Str.of_hol (o χ) (fun z hz => ?_) (χ'.symm.injective.comp χ.injective).injOn
  have h1 : χ'.symm (χ z) ∈ {z | q < Λ * ‖χ' z‖ ∧ ‖χ' z‖ < r} := by
    rw [mem_ofPred_eq, Homeomorph.apply_symm_apply]; exact hz
  have h2 : DifferentiableAt ℂ χ' (χ'.symm (χ z)) :=
    (h' _ h1).differentiableAt ((o χ').mem_nhds h1)
  have h3 : deriv χ' (χ'.symm (χ z)) ≠ 0 :=
    Koebe.deriv_ne_zero_of_injOn (o χ') h' χ'.injective.injOn h1
  have h4 : HasDerivAt χ'.symm (deriv χ' (χ'.symm (χ z)))⁻¹ (χ z) :=
    HasDerivAt.of_local_left_inverse χ'.symm.continuous.continuousAt h2.hasDerivAt h3
      (Eventually.of_forall fun w => χ'.apply_symm_apply w)
  exact
    (h4.differentiableAt.comp z
        ((h z hz).differentiableAt ((o χ).mem_nhds hz))).differentiableWithinAt

include hc hc' hQ hr hΛ

/-- **the next depth** -/
theorem lv_succ {K : ℝ} (hK : 2 ≤ K) {j : ℕ} {Ψ : ℂ ≃ₜ ℂ} (P : Lv S S' K j Ψ)
    (hH :
      ∀ i < n (l * j),
        ∃ H : ℂ → ℂ,
          MQc (Om S j i) H K ∧
            InjOn H (Om S j i) ∧
              H '' Om S j i = Om S' j i ∧
                (∀ z,
                    1 ≤ Λ * ‖S.χ j i z‖ →
                      Λ * ‖S.χ j i z‖ < r → H z = (S'.χ j i).symm (S.χ j i z)) ∧
                  (∀ i' < n (l * (j + 1)),
                      i' % n (l * j) = i →
                        ∀ z,
                          1 / r < ‖S.χ (j + 1) i' z‖ →
                            ‖S.χ (j + 1) i' z‖ ≤ 1 →
                              H z = (S'.χ (j + 1) i').symm (S.χ (j + 1) i' z)) ∧
                    ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)),
                      κ % n (l * j) = i → Lnd (Om S' j i) (H ∘ S.τ j κ) (S'.τ j κ)) :
    ∃ Φ, Lv S S' K (j + 1) Φ :=
  by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  choose H H1 H2 H3 H4 H5 H6 using fun a : Fin (n (l * j)) => hH a a.isLt
  have ho := op_mid S (fun j => hQ.pos (l * j)) j
  have ho' := op_mid S' (fun j => hQ.pos (l * j)) j
  have St :
    Stp (A := Fin (n (l * j))) (M := Fin (n (l * (j + 1))))
      (fun m => ⟨m.val % n (l * j), Nat.mod_lt _ (hQ.pos _)⟩) r Λ (fun a => S.χ j a)
      (fun a => S'.χ j a) (fun m => S.χ (j + 1) m) (fun m => S'.χ (j + 1) m) H Ψ :=
    ⟨nst_mid S hQ hr hΛ j, nst_mid S' hQ hr hΛ j, fun a z hz => P.co a a.isLt z hz, fun a => by
      rw [ho]; exact H2 a, fun a => by rw [ho, ho']; exact H3 a, fun a z h1 h2 =>
      H4 a z h1 h2, fun m z h1 h2 => H5 _ m m.isLt rfl z h1 h2⟩
  obtain ⟨Φ, g1, g2, g3⟩ := St.glue fun a => by rw [ho]; exact (H1 a).cont
  have g3' : ∀ z ∈ Zz S j, Φ z = Ψ z := fun z hz => g3 z fun a => hz a a.isLt
  have g2' : ∀ a : Fin (n (l * j)), ∀ z ∈ Om S j a, Φ z = H a z := fun a z hz =>
    g2 a z (by rw [ho]; exact hz)
  have fr : ∀ θ u, δ₀ ≤ u → Φ (Rb c θ u) = Rb c' θ u := fun θ u hu => by
    rw [g3' _
        (far_zz S hQ hr hΛ (by rw [Btt.Rb_gr hc _ (hQ.δ_pos.trans_le hu)]; exact hu) j),
      P.far θ u hu]
  refine ⟨Φ, fun i hi z hz => g1 ⟨i, hi⟩ z hz, ?_, fr, fun κ hκ => ?_⟩
  · refine
      St.loc (fun a => by rw [ho]; exact H1 a) (fun z hz => P.loc z fun i hi => hz ⟨i, hi⟩)
        (fun m z hz h1 => ?_) g1 g2 g3
    refine ⟨_, ?_, mqc_le (ring_mqc (S.hol (j + 1) m m.isLt) (S'.hol (j + 1) m m.isLt)) hK⟩
    exact ⟨ir.trans_le (hz m m.isLt), h1.trans hr⟩
  · obtain ⟨p1, p2⟩ := hQ.par j κ hκ
    have hi := Nat.mod_lt κ (hQ.pos (l * j))
    obtain ⟨v1, v2, v3, v4, -⟩ := nu_fac hc S hQ hr hΛ j _ p1
    obtain ⟨v1', v2', v3', v4', -⟩ := nu_fac hc' S' hQ hr hΛ j _ p1
    obtain ⟨g1, -, g3, g4⟩ := hQ.g j κ hκ
    obtain ⟨rr1, rr2, rr3, rr4⟩ := rg_fac L1 (S.χ j (κ % n (l * j)))
    obtain ⟨rs1, rs2, rs3, rs4⟩ := rg_fac L1 (S'.χ j (κ % n (l * j)))
    have t := S.τ_pth j κ hκ
    have gc' : ContinuousOn (fun t => far c' (Q.g j κ t)) (Icc 0 1) :=
      far_cont hc' g1 fun t ht => hQ.δ_pos.trans_le (g4 t ht)
    have k1 : ∀ t ∈ Icc (0 : ℝ) 1, far c' (Q.g j κ t) ∈ (Orb c')ᶜ := fun t ht =>
      far_orb S' hQ hr hΛ
        (by rw [far, Btt.Rb_gr hc' _ (hQ.δ_pos.trans_le (g4 t ht))]; exact g4 t ht)
    have e1 :
      EqOn (fun t => far c' (Q.g j κ t)) (Φ ∘ fun t => far c (Q.g j κ t)) (Icc 0 1) :=
      fun t ht => (fr _ _ (g4 t ht)).symm
    have e2 :
      EqOn (rg Λ (S'.χ j (κ % n (l * j)))) (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) (Icc 0 1) :=
      fun t ht => by
      obtain ⟨a1, a2⟩ := rr4 t ht
      rw [Function.comp_apply, g3' _ (ring_zz S hr hΛ hi a1 a2), P.co _ hi _ a2, rg, rg,
        Homeomorph.apply_symm_apply]
    have l1 :
      Lnd (Orb c')ᶜ (Φ ∘ fun t => far c (Q.g j κ t)) (fun t => far c' (Q.g j κ t)) :=
      Lnd.congr (lnd_refl gc' fun t ht => k1 t (Ico_subset_Icc_self ht)) e1 fun _ _ => rfl
    have l2 : Lnd (Orb c')ᶜ (Φ ∘ nu S j (Q.par j κ)) (nu S' j (Q.par j κ)) :=
      Lnd.congr (P.cls _ p1) (fun t ht => (g3' _ (v4 t ht).1).symm) fun _ _ => rfl
    have k3 : ∀ t ∈ Icc (0 : ℝ) 1, rg Λ (S'.χ j (κ % n (l * j))) t ∈ (Orb c')ᶜ :=
      fun t ht => ring_orb S' hQ hr hΛ hi (rs4 t ht).1 (rs4 t ht).2
    have l3 :
      Lnd (Orb c')ᶜ (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) (rg Λ (S'.χ j (κ % n (l * j)))) :=
      Lnd.congr (lnd_refl rs1.continuousOn fun t ht => k3 t (Ico_subset_Icc_self ht)) e2
        fun _ _ => rfl
    have l4 : Lnd (Orb c')ᶜ (Φ ∘ S.τ j κ) (S'.τ j κ) :=
      Lnd.congr (Lnd.mono (H6 ⟨_, hi⟩ κ hκ rfl) fun z hz => om_orb S' hQ hr hΛ hi hz)
        (fun x hx => (g2' ⟨_, hi⟩ _ (t.2.1 hx)).symm) fun _ _ => rfl
    have q3 : (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) 1 = (Φ ∘ S.τ j κ) 0 := by
      simp only [Function.comp_apply]; rw [rr3, t.2.2.1]
    have q2 : (Φ ∘ nu S j (Q.par j κ)) 1 = (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) 0 := by
      simp only [Function.comp_apply]; rw [v3, rr2, p2]
    have q1 : (Φ ∘ fun t => far c (Q.g j κ t)) 1 = (Φ ∘ nu S j (Q.par j κ)) 0 := by
      simp only [Function.comp_apply]; rw [v2, g3]
    change Lnd _ (Φ ∘ cat _ (cat _ (cat _ _))) (cat _ (cat _ (cat _ _)))
    rw [map_cat, map_cat, map_cat]
    refine
      Lnd.cat l1
        (Lnd.cat l2 (Lnd.cat l3 l4 q3 (by rw [← e2 i1]; exact k3 1 i1))
          (by rw [cat0]; exact q2) ?_)
        (by rw [cat0]; exact q1) (by rw [← e1 i1]; exact k1 1 i1)
    rw [q2, ← e2 i0]; exact k3 0 i0

/-- **the end of the construction for the depth `j`** -/
theorem lv_last {K : ℝ} (hK : 2 ≤ K) {j : ℕ} {Ψ : ℂ ≃ₜ ℂ} (P : Lv S S' K j Ψ) (hH : ∀ i < n (l *
    j), ∃ H : ℂ → ℂ, MQc (Ol S j i) H K ∧ InjOn H (Ol S j i) ∧ H '' Ol S j i = Ol S' j i ∧ (∀ z,
    1 ≤ Λ * ‖S.χ j i z‖ → Λ * ‖S.χ j i z‖ < r → H z = (S'.χ j i).symm (S.χ j i z)) ∧
      (∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → ∀ z, S.ρ j κ / r < ‖z - pt c κ‖ → ‖z - pt
          c κ‖ ≤ S.ρ j κ → H z = pt c' κ + S'.ρ j κ * ((S.ρ j κ : ℂ)⁻¹ * (z - pt c κ))) ∧
      ∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → Lnd (Ol S' j i) (H ∘ S.σ j κ) (S'.σ j κ)) :
    ∃ Φ : ℂ ≃ₜ ℂ, Loc univ Φ K ∧ (∀ θ u, δ₀ ≤ u → Φ (Rb c θ u) = Rb c' θ u) ∧ (∀ κ ∈ Icc 1 (n (l *
        j + 1)), Φ (pt c κ) = pt c' κ) ∧ ∀ κ ∈ Icc 1 (n (l * j + 1)), Lnd (Pts c' (n (l * j +
        1)))ᶜ (Φ ∘ S.E j κ) (S'.E j κ) := by
  obtain ⟨r0, L1, ir0, ir⟩ := ax hr hΛ
  choose H H1 H2 H3 H4 H5 H6 using fun a : Fin (n (l * j)) => hH a a.isLt
  have ho := op_last S (fun j => hQ.pos (l * j)) r0 j
  have ho' := op_last S' (fun j => hQ.pos (l * j)) r0 j
  have St : Stp (A := Fin (n (l * j))) (M := {κ : ℕ // κ ∈ Icc 1 (n (l * j + 1))})
      (fun m => ⟨m.val % n (l * j), Nat.mod_lt _ (hQ.pos _)⟩) r Λ (fun a => S.χ j a)
      (fun a => S'.χ j a) (fun m => rd (pt c m) (S.ρ j m) (S.ρ_pos j m m.property).ne') (fun m => rd
          (pt
      c' m) (S'.ρ j m) (S'.ρ_pos j m m.property).ne') H Ψ :=
    ⟨nst_last S hQ hr hΛ j, nst_last S' hQ hr hΛ j, fun a z hz => P.co a a.isLt z hz,
        fun a => by rw [ho]; exact H2 a, fun a => by rw [ho, ho']; exact H3 a, fun a z h1 h2 => H4
        a z h1 h2, fun m z h1 h2 => by
      have ρ0 := S.ρ_pos j m m.property
      rw [rd_norm _ ρ0] at h1 h2
      rw [H5 _ m m.property rfl z (by rw [div_lt_iff₀ r0]; rwa [div_lt_div_iff₀ r0 ρ0,
                                        one_mul] at h1)
          (by rwa [div_le_one ρ0] at h2), rd_symm, rd_apply]⟩
  obtain ⟨Φ, g1, g2, g3⟩ := St.glue fun a => by rw [ho]; exact (H1 a).cont
  have g3' : ∀ z ∈ Zz S j, Φ z = Ψ z := fun z hz => g3 z fun a => hz a a.isLt
  have g2' : ∀ a : Fin (n (l * j)), ∀ z ∈ Ol S j a, Φ z = H a z := fun a z hz => g2 a z (by
      rw [ho]; exact hz)
  have fr : ∀ θ u, δ₀ ≤ u → Φ (Rb c θ u) = Rb c' θ u := fun θ u hu => by
    rw [g3' _ (far_zz S hQ hr hΛ (by rw [Btt.Rb_gr hc _ (hQ.δ_pos.trans_le hu)]; exact hu) j),
        P.far θ u hu]
  have fp : ∀ κ ∈ Icc 1 (n (l * j + 1)), Φ (pt c κ) = pt c' κ := fun κ hκ => by
    rw [g1 ⟨κ, hκ⟩ _ (by rw [rd_apply, sub_self, mul_zero, norm_zero]; exact zero_le_one),
        rd_apply, sub_self, mul_zero, rd_symm, mul_zero, add_zero]
  have Fm : MapsTo Φ (Pts c (n (l * j + 1)))ᶜ (Pts c' (n (l * j + 1)))ᶜ := fun z hz ⟨κ, hκ, e⟩
      => hz ⟨κ, hκ, Φ.injective ((fp κ hκ).trans e)⟩
  refine ⟨Φ, ?_, fr, fp, fun κ hκ => ?_⟩
  · refine St.loc (fun a => by rw [ho]; exact H1 a) (fun z hz => P.loc z fun i hi => hz ⟨i, hi⟩)
      (fun m z _ _ => ?_) g1 g2 g3
    refine ⟨univ, mem_univ _, mqc_le (Str.of_hol isOpen_univ (Differentiable.differentiableOn ?_)
        ((Homeomorph.injective _).comp (Homeomorph.injective _)).injOn) hK⟩
    have : (fun z => (rd (pt c' m) (S'.ρ j m) (S'.ρ_pos j m m.property).ne').symm (rd (pt c m)
        (S.ρ j m)
        (S.ρ_pos j m m.property).ne' z)) = fun z => pt c' m + S'.ρ j m * ((S.ρ j m : ℂ)⁻¹ *
            (z - pt c m))
        := by funext z; rw [rd_symm, rd_apply]
    rw [this]; fun_prop
  · have hi := Nat.mod_lt κ (hQ.pos (l * j))
    have ρ0 := (S.ρ_pos j κ hκ).ne'
    have ρ0' := (S'.ρ_pos j κ hκ).ne'
    obtain ⟨v1, v2, v3, v4, v5⟩ := nu_fac hc S hQ hr hΛ j κ hκ
    obtain ⟨v1', v2', v3', v4', v5'⟩ := nu_fac hc' S' hQ hr hΛ j κ hκ
    obtain ⟨rr1, rr2, rr3, rr4⟩ := rg_fac L1 (S.χ j (κ % n (l * j)))
    obtain ⟨rs1, rs2, rs3, rs4⟩ := rg_fac L1 (S'.χ j (κ % n (l * j)))
    have s := S.σ_pth j κ hκ
    have s' := S'.σ_pth j κ hκ
    have w := S.ω_pth j κ hκ
    have w' := S'.ω_pth j κ hκ
    have sub : ∀ z, z ∉ Orb c → z ∈ (Pts c (n (l * j + 1)))ᶜ := fun z hz h => hz (pts_sub _ _ h)
    have sub' : (Orb c')ᶜ ⊆ (Pts c' (n (l * j + 1)))ᶜ := fun z hz h => hz (pts_sub _ _ h)
    have sb : (Orb c)ᶜ ⊆ (Pts c (n (l * j + 1)))ᶜ := fun z hz => sub z hz
    -- one side: `E ≃ ν·(rg·σ)·rad`
    have side : ∀ {c : ℂ} (hc : c ∈ M) (S : Side c n l Q r Λ R C δ₀) (ρ0 : S.ρ j κ ≠ 0),
        Lnd (Pts c (n (l * j + 1)))ᶜ (cat (cat (nu S j κ) (cat (rg Λ (S.χ j (κ % n (l * j))))
        (S.σ j κ))) (PBw.rad (rd (pt c κ) (S.ρ j κ) ρ0))) (S.E j κ) := fun {c} hc S ρ0 => by
      obtain ⟨v1, v2, v3, v4, v5⟩ := nu_fac hc S hQ hr hΛ j κ hκ
      obtain ⟨rr1, rr2, rr3, rr4⟩ := rg_fac L1 (S.χ j (κ % n (l * j)))
      have s := S.σ_pth j κ hκ
      have w := S.ω_pth j κ hκ
      have sub : ∀ z, z ∉ Orb c → z ∈ (Pts c (n (l * j + 1)))ᶜ := fun z hz h => hz (pts_sub _ _ h)
      have m1 : ∀ t ∈ Icc (0 : ℝ) 1, cat (rg Λ (S.χ j (κ % n (l * j)))) (S.σ j κ)
          t ∈ (Pts c (n (l * j + 1)))ᶜ := cat_mem (fun t ht => sub _ (ring_orb S hQ hr hΛ hi (rr4
          t ht).1 (rr4 t ht).2)) fun t ht => ol_orb S hQ hr hΛ hi (s.2.1 ht)
      have c1 : ContinuousOn (cat (rg Λ (S.χ j (κ % n (l * j)))) (S.σ j κ)) (Icc 0 1) :=
          catOn rr1.continuousOn s.1 (by rw [rr3, s.2.2.1])
      have cr : ContinuousOn (PBw.rad (rd (pt c κ) (S.ρ j κ) ρ0)) (Icc 0 1) := ((rd (pt c κ)
          (S.ρ j κ) ρ0).symm.continuous.comp (by fun_prop)).continuousOn
      refine Lnd.trans (Lnd.cat (Lnd.cat (Lnd.mono (Lnd.symm v5) fun z hz => sub z hz)
          (lnd_refl c1 fun t ht => m1 t (Ico_subset_Icc_self ht)) (by rw [cat0, v3, rr2])
          (sub _ (v4 1 i1).2)) (lnd_refl cr (seg_mem S hr hκ ρ0)) ?_ ?_) (last1 S hQ hr hΛ hκ ρ0)
      · rw [cat1, cat1, s.2.2.2, PBw.rad, rd_symm]; simp
      · rw [cat1]; exact m1 1 i1
    have e2 : EqOn (rg Λ (S'.χ j (κ % n (l * j)))) (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) (Icc 0 1) :=
        fun t ht => by
      obtain ⟨a1, a2⟩ := rr4 t ht
      rw [Function.comp_apply, g3' _ (ring_zz S hr hΛ hi a1 a2), P.co _ hi _ a2, rg, rg,
          Homeomorph.apply_symm_apply]
    have e4 : EqOn (PBw.rad (rd (pt c' κ) (S'.ρ j κ) ρ0')) (Φ ∘ PBw.rad (rd (pt c κ) (S.ρ j κ)
        ρ0)) (Icc 0 1) := fun t ht => by
      have h1 : ‖((1 - t : ℝ) : ℂ)‖ ≤ 1 := by rw [norm_real,
          Real.norm_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
      rw [Function.comp_apply, PBw.rad, PBw.rad, g1 ⟨κ, hκ⟩
        _ (by rw [Homeomorph.apply_symm_apply]; exact h1), Homeomorph.apply_symm_apply]
    have k3 : ∀ t ∈ Icc (0 : ℝ) 1, rg Λ (S'.χ j (κ % n (l * j))) t ∈ (Pts c' (n (l * j + 1)))ᶜ :=
        fun t ht => sub' (ring_orb S' hQ hr hΛ hi (rs4 t ht).1 (rs4 t ht).2)
    have cr' : ContinuousOn (PBw.rad (rd (pt c' κ) (S'.ρ j κ) ρ0')) (Icc 0 1) := ((rd (pt c' κ)
        (S'.ρ j κ) ρ0').symm.continuous.comp (by fun_prop)).continuousOn
    have l2 : Lnd (Pts c' (n (l * j + 1)))ᶜ (Φ ∘ nu S j κ) (nu S' j κ) := Lnd.congr (Lnd.mono
        (P.cls _ hκ) sub') (fun t ht => (g3' _ (v4 t ht).1).symm) fun _ _ => rfl
    have l3 : Lnd (Pts c' (n (l * j + 1)))ᶜ (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) (rg Λ (S'.χ j (κ %
        n (l * j)))) := Lnd.congr (lnd_refl rs1.continuousOn fun t ht => k3 t (Ico_subset_Icc_self
        ht)) e2 fun _ _ => rfl
    have l4 : Lnd (Pts c' (n (l * j + 1)))ᶜ (Φ ∘ S.σ j κ) (S'.σ j κ) := Lnd.congr (Lnd.mono (H6
        ⟨_, hi⟩ κ hκ rfl) fun z hz => ol_orb S' hQ hr hΛ hi hz) (fun t ht => (g2' ⟨_, hi⟩
        _ (s.2.1 ht)).symm) fun _ _ => rfl
    have l5 : Lnd (Pts c' (n (l * j + 1)))ᶜ (Φ ∘ PBw.rad (rd (pt c κ) (S.ρ j κ) ρ0))
        (PBw.rad (rd (pt c' κ) (S'.ρ j κ) ρ0')) := Lnd.congr (lnd_refl cr' (seg_mem S' hr hκ ρ0'))
        e4 fun _ _ => rfl
    have q3 : (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) 1 = (Φ ∘ S.σ j κ) 0 :=
        by simp only [Function.comp_apply]; rw [rr3, s.2.2.1]
    have q2 : (Φ ∘ nu S j κ) 1 = (Φ ∘ rg Λ (S.χ j (κ % n (l * j)))) 0 :=
        by simp only [Function.comp_apply]; rw [v3, rr2]
    have q4 : (Φ ∘ S.σ j κ) 1 = (Φ ∘ PBw.rad (rd (pt c κ) (S.ρ j κ) ρ0)) 0 :=
        by simp only [Function.comp_apply]; rw [s.2.2.2, PBw.rad, rd_symm]; simp
    have big : Lnd (Pts c' (n (l * j + 1)))ᶜ (Φ ∘ cat (cat (nu S j κ) (cat (rg Λ (S.χ j (κ % n (l
        * j)))) (S.σ j κ))) (PBw.rad (rd (pt c κ) (S.ρ j κ) ρ0))) (cat (cat (nu S' j κ)
        (cat (rg Λ (S'.χ j (κ % n (l * j)))) (S'.σ j κ))) (PBw.rad (rd (pt c' κ) (S'.ρ j κ) ρ0')))
        := by
      rw [map_cat, map_cat, map_cat]
      refine Lnd.cat (Lnd.cat l2 (Lnd.cat l3 l4 q3 (by rw [← e2 i1]; exact k3 1 i1))
          (by rw [cat0]; exact q2) (by rw [q2, ← e2 i0]; exact k3 0 i0))
          l5 (by rw [cat1, cat1]; exact q4) ?_
      rw [cat1, cat1]; exact Fm (ol_orb S hQ hr hΛ hi (s.2.1 i1))
    exact (Lnd.trans (Lnd.map (Lnd.symm (side hc S ρ0)) Φ.continuous Fm) big).trans (side hc' S'
        ρ0')

end

/-- **maps with one constant for all depths** -/
theorem exists_psi (hc : c ∈ M) (hc' : c' ∈ M) (hQ : Q.Ok n l b δ₀) (hr : 1 < r)
    (hΛ : r ≤ Λ) (S : Side c n l Q r Λ R C δ₀) (S' : Side c' n l Q r Λ R C δ₀)
    (hF : Cmp S S') :
    ∃ K : ℝ,
      ∀ j,
        ∃ Φ : ℂ ≃ₜ ℂ,
          Loc univ Φ K ∧
            (∀ θ u, δ₀ ≤ u → Φ (Rb c θ u) = Rb c' θ u) ∧
              (∀ κ ∈ Icc 1 (n (l * j + 1)), Φ (pt c κ) = pt c' κ) ∧
                ∀ κ ∈ Icc 1 (n (l * j + 1)),
                  Lnd (Pts c' (n (l * j + 1)))ᶜ (Φ ∘ S.E j κ) (S'.E j κ) :=
  by
  obtain ⟨K₁, h1⟩ := mid_map l b r Λ R C hr hΛ
  obtain ⟨K₂, h2⟩ := last_map l b r Λ R C hr hΛ
  obtain ⟨Ψ, a1, a2, a3, a4⟩ := out_map hc hc' hQ hr hΛ S S' (hF 0)
  obtain ⟨K₀, h0⟩ := Rd.Qc.mqc a1
  set K := max (max K₁ K₂) (max K₀ 2) with hK
  have k1 : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : K₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have k0 : K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have all : ∀ j, ∃ Ψ, Lv S S' K j Ψ := fun j => by
    induction j with
    |
      zero =>
      refine ⟨Ψ, fun i hi z hz => ?_, fun z _ => ⟨univ, mem_univ _, mqc_le h0 k0⟩, a3, a4⟩
      have : i = 0 := by rw [mul_zero, hQ.zero] at hi; omega
      subst this; exact a2 z hz
    | succ j ih =>
      obtain ⟨Ψ, P⟩ := ih
      refine lv_succ hc hc' S S' hQ hr hΛ k3 P fun i hi => ?_
      obtain ⟨H, b1, b2⟩ := h1 c c' n Q δ₀ hc hc' hQ S S' j i hi (hF (j + 1))
      exact ⟨H, mqc_le b1 k1, b2⟩
  refine ⟨K, fun j => ?_⟩
  obtain ⟨Ψ, P⟩ := all j
  refine lv_last hc hc' S S' hQ hr hΛ k3 P fun i hi => ?_
  obtain ⟨H, b1, b2⟩ := h2 c c' n Q δ₀ hc hc' hQ S S' j i hi (hF j)
  exact ⟨H, mqc_le b1 k2, b2⟩

end MLC.Re
