/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalForwardShift
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalPlaneApertureEnergy

/-! Finite forward-shift physical exterior floor for true inverse waves. All shifts
carry the captured input aperture into the complement; the finite polynomial is
estimated on that very aperture, not on a substituted periodic domain. -/
public section
noncomputable section
open MeasureTheory Set Filter U22P
open scoped FourierTransform InnerProductSpace
namespace C181Broader

private abbrev cut {d : ℕ} (H : Set (PhysicalSpace d)) :=
  LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H

private def translateL2 {d : ℕ} (t : PhysicalSpace d) (u : PhysicalL2 d) : PhysicalL2 d :=
  Lp.compMeasurePreserving (coeffTranslateMap t) (coeffTranslate_measure t) u

private theorem translateL2_rep {d : ℕ} (t : PhysicalSpace d) (u : PhysicalL2 d)
    {g : PhysicalSpace d → ℂ} (ug : ⇑u =ᵐ[volume] g) :
    ⇑(translateL2 t u) =ᵐ[volume] (fun x => g (x + t)) :=
  (Lp.coeFn_compMeasurePreserving u (coeffTranslate_measure t)).trans
    ((coeffTranslate_measure t).quasiMeasurePreserving.ae_eq_comp ug)

private theorem nsq {d : ℕ} {μ : Measure (PhysicalSpace d)} (v : Lp ℂ 2 μ)
    {g : PhysicalSpace d → ℂ} (h : ⇑v =ᵐ[μ] g) : ‖v‖^2 = ∫ x, ‖g x‖^2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem restrict_le {d : ℕ} (S : Set (PhysicalSpace d)) (u : PhysicalL2 d) :
    ‖cut S u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [nsq _ (LpToLpRestrictCLM_coeFn ℂ S u), nsq u EventuallyEq.rfl]
  exact setIntegral_le_integral (((memLp_two_iff_integrable_sq_norm
    (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u))) (Eventually.of_forall fun _ => sq_nonneg
      _)

private theorem translate_escape_le {d : ℕ} (t : PhysicalSpace d) (S : Set (PhysicalSpace d))
    (es : S ⊆ (fun x => x + t) ⁻¹' Sᶜ) (u : PhysicalL2 d) :
    ‖cut S (translateL2 t u)‖ ≤ ‖cut Sᶜ u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [nsq _ ((LpToLpRestrictCLM_coeFn ℂ S _).trans (ae_restrict_of_ae
      (translateL2_rep t u EventuallyEq.rfl))), nsq _ (LpToLpRestrictCLM_coeFn ℂ Sᶜ u)]
  let e := coeffTranslateMap t
  have Ei : Integrable (fun x => ‖u (e x)‖^2) volume :=
    (coeffTranslate_measure t).integrable_comp_of_integrable
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u))
  calc
    _ ≤ ∫ x in e ⁻¹' Sᶜ, ‖u (e x)‖^2 :=
      setIntegral_mono_set Ei.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
        (.of_forall es)
    _ = _ := (coeffTranslate_measure t).setIntegral_preimage_emb
      (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding (fun x => ‖u x‖^2) Sᶜ

private def L2filter {d : ℕ} (m : ℕ) (a : PhysicalSpace d) (u : PhysicalL2 d) : PhysicalL2 d :=
  ∑ j ∈ highShifts m, ∑ l ∈ Finset.range (2 * m-j + 1),
    shiftWeight m j l • translateL2 (((j + l : ℕ) : ℝ) • a) u

private theorem finite_sum_rep {d : ℕ} (s : Finset ℕ) (f : ℕ → PhysicalL2 d)
    (g : ℕ → PhysicalSpace d → ℂ) (h : ∀ i, ⇑(f i) =ᵐ[volume] g i) :
    ⇑(∑ i ∈ s, f i) =ᵐ[volume] (fun x => ∑ i ∈ s, g i x) := by
  filter_upwards [Lp.coeFn_fun_finsetSum s f, ae_all_iff.mpr h] with x hx H
  rw [hx]; simp only [H]

private theorem L2filter_rep {d : ℕ} (m : ℕ) (a : PhysicalSpace d) (u : PhysicalL2 d)
    {g : PhysicalSpace d → ℂ} (ug : ⇑u =ᵐ[volume] g) :
    ⇑(L2filter m a u) =ᵐ[volume] eq10ClassicalForwardFilter m a g := by
  apply finite_sum_rep
  intro j
  apply finite_sum_rep
  intro l
  apply (Lp.coeFn_smul (shiftWeight m j l) _).trans
  exact (translateL2_rep (((j + l : ℕ) : ℝ) • a) u ug).mono (fun x hx =>
    congrArg (fun z : ℂ => shiftWeight m j l * z) hx)

private theorem filter_inside_le {d : ℕ} (m : ℕ) (a : PhysicalSpace d)
    (S : Set (PhysicalSpace d)) (es : ∀ n : ℕ, m ≤ n → S ⊆ (fun x => x + (n : ℝ) • a) ⁻¹' Sᶜ)
    (u : PhysicalL2 d) : ‖cut S (L2filter m a u)‖ ≤ 16^m * ‖cut Sᶜ u‖ := by
  let N := ‖cut Sᶜ u‖
  have h (j l : ℕ) (hj : j ∈ highShifts m) :
      ‖cut S (translateL2 (((j + l : ℕ) : ℝ) • a) u)‖ ≤ N := by
    obtain ⟨_, hj'⟩ := Finset.mem_filter.mp hj
    exact translate_escape_le _ S (es _ (by omega)) u
  simp only [L2filter, map_sum, map_smul]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j ∈ highShifts m, ∑ l ∈ Finset.range (2 * m-j + 1), ‖shiftWeight m j l‖ * N := by
      apply Finset.sum_le_sum; intro j hj
      apply (norm_sum_le ..).trans; apply Finset.sum_le_sum
      intro l _; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h j l hj) (norm_nonneg _)
    _ ≤ _ := by
      simp_rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (shiftWeights_total m) (norm_nonneg _)

/-- True spatial escape floor with the original `2*(1+16^m)` explicit constant. -/
theorem eq10TrueShift_exterior_floor {d m : ℕ} (hm : 1 ≤ m) (a : PhysicalSpace d)
    {S : Set (PhysicalSpace d)} (hS : MeasurableSet S)
    (es : ∀ n : ℕ, m ≤ n → S ⊆ (fun x => x + (n : ℝ) • a) ⁻¹' Sᶜ)
    (f : PhysicalL2 d) (hi : Integrable (⇑f) volume)
    (hs : ∀ᵐ p ∂volume, ‖1-eq10ShiftPhase a p‖ ≤ 1 / 16 ∨ f p = 0) :
    ‖f‖^2 ≤ (2 * (1 + (16 : ℝ)^m))^2 *
      ∫ x in Sᶜ, ‖(𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) x‖^2 := by
  let g := (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ)
  obtain ⟨gm, mass⟩ := eq10Classical_inverse_global_mass f hi
  let u := gm.toLp g
  have ug : ⇑u =ᵐ[volume] g := gm.coeFn_toLp
  have un : ‖u‖ = ‖f‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((nsq u ug).trans mass)
  have rep : ⇑(u-L2filter m a u) =ᵐ[volume] (fun x => g x-eq10ClassicalForwardFilter m a g x) := by
    filter_upwards [Lp.coeFn_sub u (L2filter m a u), ug, L2filter_rep m a u ug] with x h1 h2 h3
    exact h1.trans (congrArg₂ (fun v w : ℂ => v-w) h2 h3)
  have rem : ‖u-L2filter m a u‖ ≤ (1 / 4 : ℝ)*‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [nsq _ rep, mul_pow, un, nsq f EventuallyEq.rfl]
    exact eq10TrueForward_remainder hm a (⇑f) hi (Lp.memLp f) hs
  have inn : ‖cut S u‖ ≤ (1 / 4 : ℝ)*‖u‖ + 16^m * ‖cut Sᶜ u‖ := by
    have e : cut S u = cut S (u-L2filter m a u) + cut S (L2filter m a u) := by
      rw [map_sub, sub_add_cancel]
    calc
      _ = _ := congrArg norm e
      _ ≤ _ := (norm_add_le ..).trans (add_le_add ((restrict_le _ _).trans rem)
        (filter_inside_le m a S es u))
  have both : ‖u‖ ≤ ‖cut S u‖ + ‖cut Sᶜ u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have esq := physicalPlane_aperture_sq_split S hS u
    change ‖u‖^2 - ‖cut S u‖^2 = ‖cut Sᶜ u‖^2 at esq
    nlinarith only [esq, mul_nonneg (norm_nonneg (cut S u)) (norm_nonneg (cut Sᶜ u))]
  have total : ‖u‖ ≤ 2 * (1 + (16 : ℝ)^m)*‖cut Sᶜ u‖ := by
    nlinarith only [inn, both, norm_nonneg (cut Sᶜ u),
      mul_nonneg (show (0 : ℝ) ≤ 16^m by positivity) (norm_nonneg (cut Sᶜ u))]
  have out := nsq _ ((LpToLpRestrictCLM_coeFn ℂ Sᶜ u).trans (ae_restrict_of_ae ug))
  rw [← un, ← out, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) total 2

end C181Broader
