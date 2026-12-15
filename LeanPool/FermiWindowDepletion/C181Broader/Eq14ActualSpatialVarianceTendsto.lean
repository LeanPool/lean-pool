/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualNormalizedSpatialVariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Eq14 Actual Spatial Variance Tendsto -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- The actual normalized Eq. (48) variance integral tends to zero along all
real radii, with domination by the exact integrable angular-axis energy. -/
theorem eq14_actual_spatial_variance_integral_tendsto {d : ℕ} (F A : Set (PhysicalSpace d))
    (hF : MeasurableSet F) (hA : IsCompact A) (hConv : Convex ℝ A)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] :
    Tendsto (fun R : ℝ =>
      ∫ z, ‖eq10AngularCountKernel F 0 z‖ ^ 2 *
        (volume.real A - volume.real (A ∩ ((R⁻¹ • z) +ᵥ A)))) atTop (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  let w := fun z => ‖eq10AngularCountKernel F 0 z‖ ^ 2
  let c := fun v : PhysicalSpace d => volume.real (A ∩ (v +ᵥ A))
  have hw : Integrable w volume := (eq14_angular_covariance_axis_mass F hF).1
  have hC : Measurable c := eq14_aperture_covariogram_measurable hA.measurableSet
  have hCt : Tendsto c (𝓝 0) (𝓝 (volume.real A)) :=
    eq14_convex_aperture_covariogram_zero hA.measurableSet hConv
  have hLim : Tendsto (fun R : ℝ => ∫ z, w z * (volume.real A - c (R⁻¹ • z)))
      atTop (𝓝 (∫ _ : PhysicalSpace d, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => w z * volume.real A)
    · apply Eventually.of_forall
      intro R
      have hM := hC.comp (continuous_const_smul R⁻¹).measurable
      exact hw.aestronglyMeasurable.mul (measurable_const.sub hM).aestronglyMeasurable
    · apply Eventually.of_forall
      intro R
      apply Eventually.of_forall
      intro z
      change ‖w z * (volume.real A - c (R⁻¹ • z))‖ ≤ w z * volume.real A
      have hw₀ : 0 ≤ w z := sq_nonneg _
      have hle : c (R⁻¹ • z) ≤ volume.real A :=
        measureReal_mono inter_subset_left hA.measure_lt_top.ne
      have hc₀ : 0 ≤ c (R⁻¹ • z) := measureReal_nonneg
      rw [Real.norm_of_nonneg (mul_nonneg hw₀ (sub_nonneg.mpr hle))]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hc₀) hw₀
    · exact hw.mul_const _
    · apply Eventually.of_forall
      intro z
      have hz : Tendsto (fun R : ℝ => R⁻¹ • z) atTop (𝓝 0) := by
        simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const z
      have hcz : Tendsto (fun R : ℝ => c (R⁻¹ • z)) atTop (𝓝 (volume.real A)) := hCt.comp hz
      have hA' : Tendsto (fun _ : ℝ => volume.real A) atTop (𝓝 (volume.real A)) :=
        tendsto_const_nhds
      have hw' : Tendsto (fun _ : ℝ => w z) atTop (𝓝 (w z)) := tendsto_const_nhds
      simpa only [sub_self, mul_zero] using hw'.mul (hA'.sub hcz)
  simpa only [integral_zero] using hLim

end C181Broader
