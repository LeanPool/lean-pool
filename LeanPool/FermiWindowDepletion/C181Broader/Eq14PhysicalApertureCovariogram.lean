/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14AngularCovarianceOverlapIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Eq14 Physical Aperture Covariogram -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

private theorem eq14_translate_aperture_measurable {d : ℕ} {A : Set (PhysicalSpace d)}
    (hA : MeasurableSet A) (z : PhysicalSpace d) : MeasurableSet (z +ᵥ A) := by
  have hEq : z +ᵥ A = (fun x : PhysicalSpace d => x-z) ⁻¹' A := by
    ext x
    exact eq14_mem_translated_aperture A x z
  rw [hEq]
  exact hA.preimage (measurable_id.sub measurable_const)

/-- The physical covariogram is an ordinary measurable real function. -/
theorem eq14_aperture_covariogram_measurable {d : ℕ} {A : Set (PhysicalSpace d)}
    (hA : MeasurableSet A) :
    Measurable (fun z : PhysicalSpace d => volume.real (A ∩ (z +ᵥ A))) := by
  let S : Set (PhysicalSpace d × PhysicalSpace d) := {p | p.2 - p.1 ∈ A}
  have hS : MeasurableSet S := hA.preimage (measurable_snd.sub measurable_fst)
  have hEq : (fun z : PhysicalSpace d => ((volume.restrict A) (Prod.mk z ⁻¹' S)).toReal) =
      (fun z : PhysicalSpace d => volume.real (A ∩ (z +ᵥ A))) := by
    funext z
    have hSection : Prod.mk z ⁻¹' S = z +ᵥ A := by
      ext x
      exact (eq14_mem_translated_aperture A x z).symm
    change (volume.restrict A).real (Prod.mk z ⁻¹' S) = volume.real (A ∩ (z +ᵥ A))
    rw [hSection, measureReal_restrict_apply (eq14_translate_aperture_measurable hA z),
      inter_comm (z +ᵥ A) A]
  rw [← hEq]
  exact (measurable_measure_prodMk_left (ν := volume.restrict A) hS).ennreal_toReal

/-- Exact covariance-overlap dilation at a genuinely positive real radius. -/
theorem eq14_real_aperture_covariogram_dilation {d : ℕ} (A : Set (PhysicalSpace d))
    {R : ℝ} (hR : 0 < R) (z : PhysicalSpace d) :
    volume.real ((R • A) ∩ (z +ᵥ (R • A))) =
      R^d * volume.real (A ∩ ((R⁻¹ • z) +ᵥ A)) := by
  have hShift : z +ᵥ (R • A) = R • ((R⁻¹ • z) +ᵥ A) := by
    ext x
    simp only [eq14_mem_translated_aperture, mem_smul_set_iff_inv_smul_mem₀ hR.ne', smul_sub]
  have hInter : R • (A ∩ ((R⁻¹ • z) +ᵥ A)) =
      (R • A) ∩ (R • ((R⁻¹ • z) +ᵥ A)) := smul_set_inter₀ hR.ne'
  rw [hShift, ← hInter, measureReal_def,
    Measure.addHaar_smul_of_nonneg volume hR.le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  rfl

/-- Translation continuity at zero for the exact overlap of a convex
physical aperture. DCT runs on the restricted aperture, where almost every
point is interior because the actual convex frontier is Haar-null. -/
theorem eq14_convex_aperture_covariogram_zero {d : ℕ} {A : Set (PhysicalSpace d)}
    (hA : MeasurableSet A) (hConv : Convex ℝ A) [IsFiniteMeasure (volume.restrict A)] :
    Tendsto (fun z : PhysicalSpace d => volume.real (A ∩ (z +ᵥ A))) (𝓝 0) (𝓝 (volume.real A)) :=
      by
  let W := volume.restrict A
  let u (z : PhysicalSpace d) := (z +ᵥ A).indicator (fun _ => (1 : ℝ))
  have hInt (z : PhysicalSpace d) : (∫ x, u z x ∂W) = volume.real (A ∩ (z +ᵥ A)) := by
    have hT := eq14_translate_aperture_measurable hA z
    change (∫ x, (z +ᵥ A).indicator (fun _ => (1 : ℝ)) x ∂volume.restrict A) = _
    rw [integral_indicator hT, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, measureReal_restrict_apply hT, inter_comm (z +ᵥ A) A]
  have hInner : ∀ᵐ x ∂W, x ∈ interior A :=
    ae_restrict_of_ae_eq_of_ae_restrict (interior_ae_eq_of_null_frontier (hConv.addHaar_frontier
      volume))
      (ae_restrict_mem isOpen_interior.measurableSet)
  have hLim : Tendsto (fun z => ∫ x, u z x ∂W) (𝓝 0) (𝓝 (∫ _ : PhysicalSpace d, (1 : ℝ) ∂W)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun z =>
        (measurable_const.indicator (eq14_translate_aperture_measurable hA z)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ z +ᵥ A <;> simp [u, hx]
    · exact integrable_const _
    · filter_upwards [hInner] with x hx
      have ht : Tendsto (fun z : PhysicalSpace d => x-z) (𝓝 0) (𝓝 x) := by
        simpa only [sub_zero] using (tendsto_const_nhds.sub tendsto_id : Tendsto
          (fun z : PhysicalSpace d => x-z) (𝓝 0) (𝓝 (x-0)))
      have hMem : ∀ᶠ z : PhysicalSpace d in 𝓝 0, x-z ∈ interior A :=
        ht.eventually (isOpen_interior.mem_nhds hx)
      have hEq : (fun z => u z x) =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := hMem.mono fun z hz =>
        indicator_of_mem ((eq14_mem_translated_aperture A x z).2 (interior_subset hz)) _
      exact (tendsto_congr' hEq).2 tendsto_const_nhds
  have hTarget : (∫ _ : PhysicalSpace d, (1 : ℝ) ∂W) = volume.real A := by
    change (∫ _ : PhysicalSpace d, (1 : ℝ) ∂volume.restrict A) = _
    rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  rw [hTarget] at hLim
  exact (tendsto_congr' (Eventually.of_forall hInt)).1 hLim

end C181Broader
