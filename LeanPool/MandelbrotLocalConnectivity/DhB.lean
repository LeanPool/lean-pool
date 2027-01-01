/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhA

/-! # Two close quadratic-like maps of one class, II: a tubing extends to a hybrid conjugacy

Paper proof: `notes-review/DH4-proof.md`, section 2, steps 2 and 3. No lifts to the complement of
the filled Julia set and no gluing along its boundary are needed.
* `core`: let `p`, `q` be pairs of the same class `y`, and `h₀` a quasiconformal homeomorphism of
  the plane with `h₀ ∘ p = q` on `|w| < s` that is the identity on `|z| ≥ ρ₁`. Then there is a
  quasiconformal conjugacy `φ` of `p` to `q`, conformal almost everywhere on the filled Julia set,
  with `φ = h₀` outside `p {|w| < s}`.

Proof. If `L` is a model of `p`, `L' = L ∘ h₀⁻¹` is one of `q`. Let `H`, `H'` be the
straightenings; both go to `f_y`. `b = H' ∘ h₀ ∘ H⁻¹` commutes with `f_y` outside `H (p {|w| <
s})` and is conformal near infinity, so it is the identity there. So `φ = H'⁻¹ ∘ H` is `h₀` there.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Dh
open MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit NoWanderingDomains

/-- the pair has class `y` -/
def PCls (p : ℂ → ℂ) (ρ : ℝ) (y : ℂ) : Prop := ∃ (K : ℝ) (h : ℂ ≃ₜ ℂ), Cj p ρ K h y ∧ Hl p h

lemma PCls.zero {p : ℂ → ℂ} {ρ : ℝ} {y : ℂ} (hy : y ∈ M) (h : PCls p ρ y) : p 0 ∈ Kp p := by
  obtain ⟨K, h, C, -⟩ := h
  have h1 : (0 : ℂ) ∈ h '' Kp p := by rw [C.img]; exact hy
  obtain ⟨x, hx, e⟩ := h1
  rwa [h.injective (e.trans C.zero.symm)] at hx

/-- a model of the second pair -/
lemma model_push {p q : ℂ → ℂ} {R ρ ρ₁ s : ℝ} (Q : Pair q R ρ) (h1 : ρ < ρ₁) (hsR : s < R)
    {L h₀ : ℂ ≃ₜ ℂ} {K₀ : ℝ} (hM : Mod L (p '' ball 0 s) {z : ℂ | ρ₁ < ‖z‖})
    (hL : ∀ w : ℂ, ‖w‖ < s → L (p w) = w) (hq : IsQCGeometric h₀ K₀)
    (ha : ∀ w : ℂ, ‖w‖ < s → h₀ (p w) = q w) (hi : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → h₀ z = z) :
    Mod (h₀.symm.trans L) (q '' ball 0 s) {z : ℂ | ρ₁ < ‖z‖} ∧
      (∀ w : ℂ, ‖w‖ < s → h₀.symm.trans L (q w) = w) ∧
        h₀ '' (p '' ball 0 s) = q '' ball 0 s :=
  by
  have hsD : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have him : h₀ '' (p '' ball 0 s) = q '' ball 0 s :=
    by rw [image_image]; exact image_congr fun w hw => ha w (mem_ball_zero_iff.1 hw)
  have hi' : ∀ z : ℂ, ρ₁ < ‖z‖ → h₀.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq]; exact (hi z hz.le).symm
  have hL' : ∀ w : ℂ, ‖w‖ < s → h₀.symm.trans L (q w) = w := fun w hw => by
    rw [Homeomorph.trans_apply, ← ha w hw, h₀.symm_apply_apply, hL w hw]
  have hQm : ∀ z, Qm (h₀.symm.trans L) z = Qm L (h₀.symm z) := fun z => rfl
  have hmaps : MapsTo (Qm (h₀.symm.trans L)) {z : ℂ | ρ₁ < ‖z‖} {z : ℂ | ρ₁ < ‖z‖} :=
    fun z hz => by rw [hQm, hi' z hz]; exact hM.maps hz
  obtain ⟨K, hK⟩ := hM.qc
  refine
    ⟨⟨⟨_, hK.comp (symm_geometric hq)⟩, Q.image_open isOpen_ball hsD, hM.openO, ?_, ?_,
        hmaps, fun z hz => ?_, fun z hz h => ?_, hM.bdd, fun z hz => ?_⟩,
      hL', him⟩
  · obtain ⟨j, j1, j2⟩ := Q.inv
    refine (j1.mono (image_mono hsD)).congr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hL' w (mem_ball_zero_iff.1 hw), j2 w (hsD hw)]
  · exact hM.holO.congr fun z hz => by rw [Homeomorph.trans_apply, hi' z hz]
  · rw [hQm]; refine hM.out _ fun h => hz ?_
    rw [← him]; exact ⟨_, h, h₀.apply_symm_apply z⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    exact absurd h (not_lt.2 ((Q.bd _ (hsD hw)).trans h1.le))
  · have h2 : ∀ n : ℕ, (Qm (h₀.symm.trans L))^[n] z = (Qm L)^[n] z := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hQm,
          hi' _ (hM.maps.iterate n hz)]
    simp only [h2]; exact hM.esc z hz

/-- **A tubing extends to a hybrid conjugacy.** -/
theorem core {p q : ℂ → ℂ} {R ρ ρ₁ s : ℝ} {y : ℂ} (P : Pair p R ρ) (Q : Pair q R ρ) (hy : y ∈ M)
  (Cp : PCls p ρ y) (Cq : PCls q ρ y) (h1 : ρ < ρ₁) (hs0 : 0 < s) (hs : ρ₁ < s ^ 2) (hs' : (1 + ρ)
  / 2 ≤ s ^ 2) (hsR : s < R)
    {h₀ : ℂ ≃ₜ ℂ} {K₀ : ℝ} (hq : IsQCGeometric h₀ K₀) (ha : ∀ w : ℂ, ‖w‖ < s → h₀ (p w) = q w)
      (hi : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → h₀ z = z) :
    ∃ (φ L L' : ℂ ≃ₜ ℂ) (K : ℝ), IsQCGeometric φ K ∧ Mod L (p '' ball 0 s) {z : ℂ | ρ₁ < ‖z‖}
      ∧ (∀ w : ℂ, ‖w‖ < s → L (p w) = w) ∧ (∀ w : ℂ, ‖w‖ < s → L' (q w) = w) ∧ (∀ z, φ (Qm L z) =
      Qm L' (φ z)) ∧
      φ '' (p '' ball 0 s) = q '' ball 0 s ∧ (∀ z, z ∉ p '' ball 0 s → φ z = h₀ z) ∧ ∀ᵐ z,
        z ∈ Kp p → DifferentiableAt ℂ φ z := by
  have hsD : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball hsR.le
  obtain ⟨L, K, hLK, hM, hL, hA⟩ := model P h1 hs0 hs hsR
  obtain ⟨hM', hL', him⟩ := model_push Q h1 hsR hM hL hq ha hi
  set L' := h₀.symm.trans L with hLd
  obtain ⟨H, y₁, K₁, m₁, c₁, l₁, d₁, o₁⟩ := cj_of P hs0 hs' hsR hM hL (Cp.zero hy)
  obtain ⟨H', y₂, K₂, m₂, c₂, l₂, d₂, o₂⟩ := cj_of Q hs0 hs' hsR hM' hL' (Cq.zero hy)
  obtain rfl : y = y₁ := by obtain ⟨_, _, C, l⟩ := Cp; exact uniq P hy m₁ C l c₁ l₁
  obtain rfl : y = y₂ := by obtain ⟨_, _, C, l⟩ := Cq; exact uniq Q hy m₂ C l c₂ l₂
  set A := p '' ball 0 s with hAd
  set O := {z : ℂ | ρ₁ < ‖z‖} with hO
  have hρ₁ : 0 < ρ₁ := P.nonneg.trans h1
  -- the comparison map
  set b : ℂ ≃ₜ ℂ := H.symm.trans (h₀.trans H') with hb
  have hbz : ∀ z, b (H z) = H' (h₀ z) := fun z => by rw [hb]; simp
  have hOid : ∀ z ∈ O, h₀ z = z := fun z hz => hi z (le_of_lt hz)
  have hcomm : ∀ z, z ∉ A → b (f y (H z)) = f y (b (H z)) := fun z hz => by
    rw [← d₁, hbz, hbz, hOid _ (hM.out z hz), ← d₂]
    change H' (Qm L z) = H' (Qm L (h₀.symm (h₀ z)))
    rw [h₀.symm_apply_apply]
  have hoO : IsOpen (H '' O) := H.isOpenMap _ hM.openO
  have hbd : DifferentiableOn ℂ b (H '' O) := by
    have h2 : DifferentiableOn ℂ H.symm (H '' O) := by
      rintro _ ⟨z, hz, rfl⟩
      refine (HasDerivAt.of_local_left_inverse (f := H) (f' := deriv H z)
        H.symm.continuous.continuousAt ?_ (Koebe.deriv_ne_zero_of_injOn hM.openO o₁
        H.injective.injOn hz) (Eventually.of_forall
        H.apply_symm_apply)).differentiableAt.differentiableWithinAt
      rw [H.symm_apply_apply]; exact (o₁.differentiableAt (hM.openO.mem_nhds hz)).hasDerivAt
    refine (o₂.comp h2 fun u hu => ?_).congr fun u hu => ?_
    · obtain ⟨z, hz, rfl⟩ := hu; rwa [H.symm_apply_apply]
    · obtain ⟨z, hz, rfl⟩ := hu
      rw [hbz, Function.comp, H.symm_apply_apply, hOid z hz]
  have hAO : ∀ z ∈ O, z ∉ A := fun z hz h => hM.disj z h hz
  obtain ⟨S, hS⟩ : ∃ S, ∀ u : ℂ, S < ‖u‖ → u ∈ H '' O := by
    have h2 : Bornology.IsBounded (H '' Oᶜ) := ((hM.bdd.isCompact_closure.image
      H.continuous).isBounded).subset (image_mono subset_closure)
    obtain ⟨S, hS⟩ := h2.exists_norm_le
    refine ⟨S, fun u hu => ⟨H.symm u, ?_, H.apply_symm_apply u⟩⟩
    by_contra h
    exact absurd (hS u ⟨_, h, H.apply_symm_apply u⟩) (not_le.2 hu)
  obtain ⟨S', hS'⟩ := far_id (b := b) (y := y) (S := S) (hbd.mono fun u hu => hS u hu)
    fun u hu => by
    obtain ⟨z, hz, rfl⟩ := hS u hu
    exact hcomm z (hAO z hz)
  have hOc : IsPreconnected (H '' O) := by
    have h2 : O = (fun z : ℂ => (ρ₁ : ℂ) * z) '' {w : ℂ | 1 < ‖w‖} := by
      ext z; constructor
      · intro hz
        have hz : ρ₁ < ‖z‖ := hz
        have h3 : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast hρ₁.ne'
        refine ⟨z / ρ₁, ?_, by field_simp⟩
        change 1 < ‖z / ρ₁‖
        rw [norm_div, norm_real, Real.norm_of_nonneg hρ₁.le, one_lt_div hρ₁]; exact hz
      · rintro ⟨w, hw, rfl⟩
        have hw : 1 < ‖w‖ := hw
        change ρ₁ < ‖(ρ₁ : ℂ) * w‖
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ₁.le]; nlinarith
    rw [h2, image_image]
    exact ArmWire.ext_preconn.image _ (H.continuous.comp (by fun_prop)).continuousOn
  set T := max S S' + 1 with hT
  have hTn : ∀ u : ℂ, max S S' < ‖u‖ → u ∈ H '' O ∧ b u = u := fun u hu => ⟨hS u ((le_max_left _
    _).trans_lt hu), hS' u ((le_max_right _ _).trans_lt hu)⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℂ, max S S' < ‖u₀‖ := ⟨((|T| : ℝ) : ℂ),
    by rw [norm_real, Real.norm_of_nonneg (abs_nonneg _)]; linarith [le_abs_self T]⟩
  have hOe : EqOn b id (H '' O) := by
    refine (hbd.analyticOnNhd hoO).eqOn_of_preconnected_of_eventuallyEq
      (differentiableOn_id.analyticOnNhd hoO) hOc (hTn u₀ hu₀).1 ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu₀] with u hu using (hTn
      u hu).2
  have hXc : IsPreconnected (H '' Aᶜ) := by
    have h2 : Aᶜ = L.symm '' {z : ℂ | s ≤ ‖z‖} := by
      rw [hA]; ext z; constructor
      · intro hz; exact ⟨L z, not_lt.1 (show ¬ ‖L z‖ < s from hz), L.symm_apply_apply z⟩
      · rintro ⟨w, hw, rfl⟩ h
        have h : ‖L (L.symm w)‖ < s := h
        rw [L.apply_symm_apply] at h; exact absurd h (not_lt.2 hw)
    rw [h2, image_image]
    exact (ext_conn hs0).image _ (H.continuous.comp L.symm.continuous).continuousOn
  have hXe : EqOn b id (H '' Aᶜ) := by
    obtain ⟨z₀, hz₀, e₀⟩ := (hTn u₀ hu₀).1
    refine out_id (y := y) (Y := H '' O) hXc ?_ ?_ ?_ hOe (z₀ := u₀) ⟨z₀, hAO z₀ hz₀, e₀⟩
      (hTn u₀ hu₀).2
    · rintro _ ⟨z, hz, rfl⟩ h2
      rw [hbz] at h2
      have h3 := H'.injective (h2.trans c₂.zero.symm)
      rw [← ha 0 (by rwa [norm_zero])] at h3
      exact hz ⟨0, mem_ball_self hs0, (h₀.injective h3).symm⟩
    · rintro _ ⟨z, hz, rfl⟩; exact hcomm z hz
    · rintro _ ⟨z, hz, rfl⟩; rw [← d₁]; exact mem_image_of_mem H (hM.out z hz)
  -- the conjugacy
  set φ : ℂ ≃ₜ ℂ := H.trans H'.symm with hφ
  have hφz : ∀ z, z ∉ A → φ z = h₀ z := fun z hz => by
    change H'.symm (H z) = h₀ z
    rw [Homeomorph.symm_apply_eq, ← hbz]; exact (hXe ⟨z, hz, rfl⟩).symm
  refine ⟨φ, L, L', _, (symm_geometric c₂.qc).comp c₁.qc, hM, hL, hL', fun z => ?_, ?_, hφz, ?_⟩
  · change H'.symm (H (Qm L z)) = Qm L' (H'.symm (H z))
    rw [Homeomorph.symm_apply_eq, d₂, H'.apply_symm_apply, d₁]
  · rw [← him, ← compl_inj_iff, ← image_compl_eq φ.bijective, ← image_compl_eq h₀.bijective]
    exact image_congr hφz
  · filter_upwards [l₁, ae_symm (symm_geometric c₁.qc) (l₂.symm c₂)] with z a1 a2 hz
    have h2 : H z ∈ FJ y := by rw [← c₁.img]; exact mem_image_of_mem H hz
    exact (a2 h2).1.comp z (a1 hz)

end MLC.Dh
