/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualNormalizedSpatialVariance
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10SynthesisConcentration
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Half Threshold Count -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise

namespace C181Broader

/-- Fixed half-threshold count differs from the trace by at most twice the
actual variance. This assertion does not control exponentially small gaps. -/
theorem eq14_half_threshold_count_variance_bound {I : Type*} (ell : I → ℝ) (H : Finset I)
    (hSum : Summable ell) (hSq : Summable (fun i => ell i ^ 2))
    (hE : ∀ i, 0 ≤ ell i ∧ ell i ≤ 1) (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) :
    |(H.card : ℝ) - ∑' i, ell i| ≤ 2 * ∑' i, (ell i - ell i ^ 2) := by
  classical
  let a (i : I) : ℝ := if i ∈ H then 1 else 0
  have hZero (i : I) (hi : i ∉ H) : a i = 0 := by simp only [a, ite_eq_right hi]
  have hA : HasSum a (H.card : ℝ) := by
    have hp : HasSum a (∑ i ∈ H, a i) :=
      hasSum_sum_of_ne_finset_zero (f := a) (L := SummationFilter.unconditional I) hZero
    have hCard : (∑ i ∈ H, a i) = (H.card : ℝ) := by simp [a]
    rwa [hCard] at hp
  have hPoint (i : I) : ‖a i - ell i‖ ≤ 2 * (ell i - ell i^2) := by
    obtain ⟨hl, hu⟩ := hE i
    by_cases hi : i ∈ H
    · have hh := (hH i).1 hi
      rw [show a i = 1 by simp only [a, ite_eq_left hi], Real.norm_of_nonneg (sub_nonneg.mpr hu)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]
    · have hh : ell i ≤ (1 : ℝ) / 2 := le_of_lt (lt_of_not_ge (fun h => hi ((hH i).2 h)))
      rw [hZero i hi, Real.norm_of_nonpos (by linarith only [hl])]
      nlinarith only [mul_nonneg hl (sub_nonneg.mpr hh)]
  have hD := (hA.summable.sub hSum).norm
  calc
    _ = ‖∑' i, (a i - ell i)‖ := by rw [hA.summable.tsum_sub hSum, hA.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' i, ‖a i - ell i‖ := norm_tsum_le_tsum_norm hD
    _ ≤ ∑' i, 2 * (ell i - ell i^2) := hD.tsum_mono ((hSum.sub hSq).mul_left 2) hPoint
    _ = _ := tsum_mul_left

private theorem eq14_spatial_eigen_contraction_unit_interval {X Y I : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (hG : ‖G‖ ≤ 1) (u : HilbertBasis I ℂ Y) (ell : I → ℝ)
    (he : ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    ∀ i, 0 ≤ ell i ∧ ell i ≤ 1 := by
  intro i
  have hEnergy : ‖G.adjoint (u i)‖ ^ 2 = ell i := by
    have h := G.adjoint.apply_norm_sq_eq_inner_adjoint_right (u i)
    rw [adjoint_adjoint] at h
    change _ = (inner ℂ (u i) (G (G.adjoint (u i)))).re at h
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.norm_eq_one] at h
    simpa using h
  have hAdjNorm : ‖G.adjoint‖ ≤ 1 := calc
    _ = ‖G‖ := ContinuousLinearMap.adjoint.norm_map G
    _ ≤ 1 := hG
  have hCap : ‖G.adjoint (u i)‖ ≤ 1 := by
    calc
      _ ≤ ‖G.adjoint‖ * ‖u i‖ := G.adjoint.le_opNorm (u i)
      _ ≤ _ := by rw [u.orthonormal.norm_eq_one, mul_one]; exact hAdjNorm
  refine ⟨hEnergy ▸ sq_nonneg _, ?_⟩
  rw [← hEnergy]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hCap 2

/-- Every eigenvalue of the true physical spatial Gram is in [0,1], using
the exact original aperture synthesis contraction on the same measures. -/
theorem eq14_actual_spatial_eigen_unit_interval {d : ℕ} {I : Type*}
    (F H : Set (PhysicalSpace d)) (hF : MeasurableSet F) (hH : MeasurableSet H)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict H)]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict H))) (ell : I → ℝ)
    (he :
      let G := (eq10PhysicalSynthesis d).operator
        (volume.restrict (eq10CycleBand F)) (volume.restrict H)
      ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) :
    ∀ i, 0 ≤ ell i ∧ ell i ≤ 1 :=
  eq14_spatial_eigen_contraction_unit_interval
    ((eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict H))
    (eq10Synthesis_opNorm_le_one hF hH) u ell he

/-- Fully normalized fixed-half count error for the original physical
aperture, with the literal Eq. (48) variance on the right. -/
theorem eq14_actual_half_threshold_count_bound {d : ℕ} {I : Type*}
    (F A : Set (PhysicalSpace d)) (hF : MeasurableSet F) (hA : IsCompact A) {R : ℝ} (hR : 0 < R)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict (R •
      A))]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A)))) (ell : I → ℝ) (H : Finset I)
    (he :
      let G := (eq10PhysicalSynthesis d).operator
        (volume.restrict (eq10CycleBand F)) (volume.restrict (R • A))
      ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i)
    (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) :
    |(H.card : ℝ) / R^d - volume.real A * volume.real F / (2 * Real.pi)^d| ≤
      2 * ∫ z, ‖eq10AngularCountKernel F 0 z‖^2 *
        (volume.real A - volume.real (A ∩ ((R⁻¹ • z) +ᵥ A))) := by
  have hPow : 0 < R^d := pow_pos hR _
  have hT := eq14_actual_real_radius_spatial_trace F A hR.le u ell he
  have hSq := eq14_actual_physical_spatial_trace_sq F (R • A) u ell he
  have hE := eq14_actual_spatial_eigen_unit_interval F (R • A) hF (hA.smul R).measurableSet u ell
    he
  have hB := eq14_half_threshold_count_variance_bound ell H hT.1 hSq.1 hE hH
  have hV := eq14_actual_normalized_spatial_variance F A hF hA hR u ell he
  calc
    _ = |((H.card : ℝ) - ∑' i, ell i) / R^d| := by
      rw [sub_div, hT.2, mul_div_cancel_right₀ _ hPow.ne']
    _ = |(H.card : ℝ) - ∑' i, ell i| / R^d := by
      rw [abs_div, abs_of_pos hPow]
    _ ≤ (2 * ∑' i, (ell i - ell i^2)) / R^d := (div_le_div_iff_of_pos_right hPow).2 hB
    _ = _ := by rw [mul_div_assoc, hV]

end C181Broader
