/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14PhysicalApertureCovariogram
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualAngularSpatialTraceSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Eq14 Actual Normalized Spatial Variance -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Pointwise InnerProductSpace

namespace C181Broader

/-- Exact normalized native variance identity (48), at each positive real
radius. Both traces are computed on the same actual physical eigenspaces;
the integrable function is the true angular covariance-axis energy. -/
theorem eq14_actual_normalized_spatial_variance {d : ℕ} {I : Type*}
    (F A : Set (PhysicalSpace d)) (hF : MeasurableSet F) (hA : IsCompact A) {R : ℝ} (hR : 0 < R)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (R • A))]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ)
    (he :
      let G := (eq10PhysicalSynthesis d).operator
        (volume.restrict (eq10CycleBand F)) (volume.restrict (R • A))
      ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    (∑' i, (ell i - ell i ^ 2)) / R^d =
      ∫ z, ‖eq10AngularCountKernel F 0 z‖ ^ 2 *
        (volume.real A - volume.real (A ∩ ((R⁻¹ • z) +ᵥ A))) := by
  let : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  let H := R • A
  let w := fun z => ‖eq10AngularCountKernel F 0 z‖ ^ 2
  let c := fun z : PhysicalSpace d => volume.real (A ∩ ((R⁻¹ • z) +ᵥ A))
  obtain ⟨hw, hwm⟩ := eq14_angular_covariance_axis_mass F hF
  change Integrable w volume at hw
  change (∫ z, w z) = volume.real (eq10CycleBand F) at hwm
  have hcMeasure : Measurable c :=
    (eq14_aperture_covariogram_measurable hA.measurableSet).comp (continuous_const_smul
      R⁻¹).measurable
  have hcBound (z : PhysicalSpace d) : ‖c z‖ ≤ volume.real A := by
    rw [Real.norm_of_nonneg (measureReal_nonneg : 0 ≤ c z)]
    exact measureReal_mono inter_subset_left hA.measure_lt_top.ne
  have hMul : Integrable (fun z => w z * c z) volume :=
    hw.mul_bdd hcMeasure.aestronglyMeasurable (Eventually.of_forall hcBound)
  have hConst : Integrable (fun z => w z * volume.real A) volume := hw.mul_const _
  have hVolH : volume.real H = R^d * volume.real A := by
    change volume.real (R • A) = _
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hR.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    rfl
  have hTrace := eq14_actual_physical_spatial_trace F H u ell he
  have hSq := eq14_actual_physical_spatial_trace_sq F H u ell he
  have hSq' : (∑' i, ell i ^ 2) = R^d * ∫ z, w z * c z := by
    calc
      _ = ∫ z, w z * volume.real (H ∩ (z +ᵥ H)) :=
        hSq.2.trans (eq14_angular_covariance_overlap_integral F H hF (hA.smul R).measurableSet)
      _ = ∫ z, R^d * (w z * c z) := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        change w z * volume.real ((R • A) ∩ (z +ᵥ (R • A))) = R^d * (w z * c z)
        rw [eq14_real_aperture_covariogram_dilation A hR]
        change w z * (R^d * c z) = R^d * (w z * c z)
        ring
      _ = _ := integral_const_mul _ _
  change (∑' i, (ell i - ell i ^ 2)) / R^d = ∫ z, w z * (volume.real A - c z)
  rw [hTrace.1.tsum_sub hSq.1, hTrace.2, hSq', hVolH]
  calc
    _ = volume.real A * volume.real (eq10CycleBand F) - ∫ z, w z * c z := by
      field_simp [hR.ne']
    _ = (∫ z, w z * volume.real A) - ∫ z, w z * c z := by
      rw [integral_mul_const, hwm, mul_comm (volume.real (eq10CycleBand F)) (volume.real A)]
    _ = _ := by
      rw [← integral_sub hConst hMul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      exact (mul_sub (w z) (volume.real A) (c z)).symm

end C181Broader
