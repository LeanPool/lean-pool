/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import Mathlib.Probability.HasLaw
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Shift.Walk
import Mathlib.MeasureTheory.Measure.Prod

/-! The normal score for a simultaneous drift of the increments of the two-sided walk. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The linear coefficient in the density for drift `b / W` per edge. -/
noncomputable def smoothGridScore {K : ℕ} (W : ℝ) (v : ℝ≥0) (ξ : GridEdge K → ℝ) : ℝ :=
  (∑ j, ξ j) / (W * (v : ℝ))

/-- The variance of the score for drift `b / W` per edge. -/
noncomputable def smoothGridScoreVariance (K : ℕ) (W : ℝ) (v : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (2 * K / (W ^ 2 * (v : ℝ)))

private theorem smooth_gridEdge_card (K : ℕ) : Fintype.card (GridEdge K) = 2 * K := by
  rw [Fintype.card_coe, Int.card_Ico]
  omega

theorem smooth_gridScoreVariance_ne_zero {K : ℕ} (hK : 0 < K) {W : ℝ} (hW : 0 < W)
    {v : ℝ≥0} (hv : v ≠ 0) : smoothGridScoreVariance K W v ≠ 0 := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  exact ne_of_gt (Real.toNNReal_pos.mpr (by positivity))

theorem smooth_hasLaw_gridScore {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (K : ℕ) {W : ℝ} (hW : 0 < W) {v : ℝ≥0} (hv : v ≠ 0) :
    HasLaw (fun z : α × (GridEdge K → ℝ) => smoothGridScore W v z.2)
      (gaussianReal 0 (smoothGridScoreVariance K W v)) (P.prod (gaussIncrLaw (GridEdge K) v)) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let a : ℝ := (W * (v : ℝ))⁻¹
  have h := hasLaw_sum_mul_gaussIncrLaw (GridEdge K) v (fun _ => a)
  have he (ξ : GridEdge K → ℝ) : (∑ j, a * ξ j) = smoothGridScore W v ξ := by
    rw [← Finset.mul_sum]
    simp only [a, smoothGridScore, div_eq_mul_inv, mul_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, smooth_gridEdge_card, nsmul_eq_mul] at h
  have hvEq : Real.toNNReal ((↑(2 * K) : ℝ) * a ^ 2) * v = smoothGridScoreVariance K W v := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), smoothGridScoreVariance,
      Real.coe_toNNReal _ (by positivity)]
    push_cast
    dsimp [a]
    field_simp
  rw [hvEq] at h
  exact h.comp (measurePreserving_snd (μ := P) (ν := gaussIncrLaw (GridEdge K) v)).hasLaw

theorem smooth_integral_gridShift {α : Type*} [MeasurableSpace α] (P : Measure α)
 (K : ℕ) {W : ℝ} (hW : 0 < W) {v : ℝ≥0} (hv : v ≠ 0)
    (b : ℝ) (f : α × (GridEdge K → ℝ) → ℝ) :
    ∫ z, f (z.1, z.2 + fun _ => b / W) ∂(P.prod (gaussIncrLaw (GridEdge K) v)) =
      ∫ z, f z * Real.exp (b * smoothGridScore W v z.2 -
        b ^ 2 * (smoothGridScoreVariance K W v : ℝ) / 2)
        ∂(P.prod (gaussIncrLaw (GridEdge K) v)) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  rw [integral_prod_gaussIncrLaw_add_const P K v hv]
  congr 1
  funext z
  congr 2
  rw [smoothGridScore, smoothGridScoreVariance, Real.coe_toNNReal _ (by positivity)]
  field_simp

end FPPCurvature
