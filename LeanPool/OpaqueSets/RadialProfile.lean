/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exact mass of the squared section scale on an ellipsoid of offsets. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal

/-- Squared relative radius of a two-plane section, extended by zero beyond
the projected ellipsoid. The argument is the ellipsoid gauge. -/
noncomputable def squaredSectionScale (r : ℝ) : ℝ :=
  (Iic (1 : ℝ)).indicator (fun t => 1 - t ^ 2) r

private theorem radial_polynomial_integral (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k * (1 - t ^ 2)) = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 3) := by
  have eqf : (fun t : ℝ => t ^ k * (1 - t ^ 2)) = fun t => t ^ k - t ^ (k + 2) := by
    funext t
    rw [pow_add]
    ring
  rw [eqf, intervalIntegral.integral_sub
    (show IntervalIntegrable (fun t : ℝ => t ^ k) volume 0 1 from
      (continuous_id.pow k).intervalIntegrable _ _)
    (show IntervalIntegrable (fun t : ℝ => t ^ (k + 2)) volume 0 1 from
      (continuous_id.pow (k + 2)).intervalIntegrable _ _), integral_pow, integral_pow]
  have hden : (k : ℝ) + 2 + 1 = (k : ℝ) + 3 := by ring
  simp [hden]

private theorem norm_profile_integral (m : ℕ) :
    (∫ x : Space m, squaredSectionScale ‖x‖) = 2 / ((m : ℝ) + 2) * unitVolume m := by
  cases m with
  | zero =>
    have hv : (volume : Measure (Space 0)) = Measure.dirac 0 :=
      volume_euclideanSpace_eq_dirac (Fin 0)
    simp [hv, squaredSectionScale, unitVolume, Measure.real, Metric.mem_closedBall]
  | succ k =>
    have hf : (fun y : ℝ => y ^ k • squaredSectionScale y) =
        (Iic (1 : ℝ)).indicator (fun y => y ^ k * (1 - y ^ 2)) := by
      funext y
      by_cases hy : y ∈ Iic (1 : ℝ) <;> simp [squaredSectionScale, hy, smul_eq_mul]
    have hi : (∫ y in Ioi (0 : ℝ), y ^ k • squaredSectionScale y) =
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 3) := by
      rw [hf, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Set.inter_comm, Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one,
        radial_polynomial_integral]
    rw [integral_fun_norm_addHaar volume squaredSectionScale, finrank_euclideanSpace_fin]
    simp only [Nat.succ_sub_one, nsmul_eq_mul]
    rw [hi]
    simp only [smul_eq_mul]
    have hball : volume.real (ball (0 : Space (k + 1)) 1) = unitVolume (k + 1) := by
      exact (addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : Space (k + 1)) 1).symm
    rw [hball]
    have hone : 0 < (k : ℝ) + 1 := by positivity
    have hthree : 0 < (k : ℝ) + 3 := by positivity
    have hden : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
    push_cast
    simp only [hden]
    field_simp [hone.ne', hthree.ne']; ring

/-- For any ellipsoid represented by an invertible linear gauge T, the average
of the squared section scale over its interior is 2/(m+2). The formula also
covers the zero-dimensional offset space. -/
theorem ellipsoid_profile_mass {m : ℕ} (T : Space m ≃L[ℝ] Space m) :
    (∫ y : Space m, squaredSectionScale ‖T y‖) =
      2 / ((m : ℝ) + 2) * volume.real (T ⁻¹' closedBall (0 : Space m) 1) := by
  let c := ENNReal.ofReal |(LinearMap.det T.toLinearEquiv.toLinearMap)⁻¹|
  have hmap : Measure.map T volume = c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume T.toLinearEquiv.isUnit_det'.ne_zero
  have hvol : volume.real (T ⁻¹' closedBall (0 : Space m) 1) = c.toReal * unitVolume m := by
    rw [Measure.real, ← Measure.map_apply T.continuous.measurable isClosed_closedBall.measurableSet,
      hmap, smul_apply, smul_eq_mul, ENNReal.toReal_mul]; rfl
  have hint := T.toHomeomorph.measurableEmbedding.integral_map (μ := (volume : Measure (Space m)))
    (fun y : Space m => squaredSectionScale ‖y‖)
  change (∫ y : Space m, squaredSectionScale ‖y‖ ∂Measure.map T volume) =
    (∫ y : Space m, squaredSectionScale ‖T y‖) at hint
  rw [← hint, hmap, integral_smul_measure, norm_profile_integral, hvol, smul_eq_mul]
  ring

end OpaqueSets
