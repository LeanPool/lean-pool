/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.GaussianShift
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Shift.Tilt
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Shift.TiltBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Differentiation of Gaussian walk observables that intertwine a tilt and a uniform drift. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
variable {K : ℕ} (hK : 0 < K) {W : ℝ} (hW : 0 < W) {v : ℝ≥0} (hv : v ≠ 0)


variable (f : ℝ → α × (GridEdge K → ℝ) → ℝ)
variable (hf : ∀ x b z, f (x + b) z = f x (z.1, z.2 + fun _ => b / W))

include hf hW hv in
omit [IsProbabilityMeasure P] in
private theorem smooth_gridExpectation_shift (x : ℝ) :
    (fun b => ∫ z, f (x + b) z ∂(P.prod (gaussIncrLaw (GridEdge K) v))) =
      fun b => ∫ z, f x z * Real.exp (b * smoothGridScore W v z.2 - b ^ 2 *
        ((smoothGridScoreVariance K W v) : ℝ) / 2) ∂(P.prod (gaussIncrLaw (GridEdge K) v)) := by
  funext b
  simp_rw [hf x b]
  exact smooth_integral_gridShift P K hW hv b (f x)

include hf hK hW hv in
theorem smooth_gridExpectation_contDiff (hL : MemLp (f 0) 2 (P.prod (gaussIncrLaw (GridEdge K) v)))
  :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ z, f x z ∂(P.prod (gaussIncrLaw (GridEdge K) v))) := by
  have h := smooth_gridExpectation_shift P hW hv f hf 0
  simp only [zero_add] at h
  rw [h]
  exact contDiff_integral_mul_exp_gaussian (P.prod (gaussIncrLaw (GridEdge K) v)) (fun z =>
    smoothGridScore W v z.2) (smoothGridScoreVariance K W v)
    (smooth_gridScoreVariance_ne_zero hK hW hv) (smooth_hasLaw_gridScore P K hW hv) _ hL

theorem smooth_exists_abs_iteratedDeriv_gridExpectation_le (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [MeasurableSpace α]
      (P : Measure α) [IsProbabilityMeasure P] {K : ℕ}, 0 < K →
      ∀ {W : ℝ}, 0 < W → ∀ {v : ℝ≥0}, v ≠ 0 →
      ∀ (f : ℝ → α × (GridEdge K → ℝ) → ℝ),
        (∀ x b z, f (x + b) z = f x (z.1, z.2 + fun _ => b / W)) →
      ∀ (x : ℝ), MemLp (f x) 2 (P.prod (gaussIncrLaw (GridEdge K) v)) →
        |iteratedDeriv j (fun b => ∫ z, f b z ∂(P.prod (gaussIncrLaw (GridEdge K) v))) x| ≤
          C * ((smoothGridScoreVariance K W v) : ℝ) ^ ((j : ℝ) / 2) * Real.sqrt (∫ z,
            f x z ^ 2 ∂(P.prod (gaussIncrLaw (GridEdge K) v))) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDeriv_integral_mul_exp_gaussian_le j
  refine ⟨C, hC, ?_⟩
  intro α _ P _ K hK W hW v hv f hf x hL
  have hx := congrFun (iteratedDeriv_comp_const_add j (fun b => ∫ z, f b z ∂(P.prod (gaussIncrLaw
    (GridEdge K) v))) x) 0
  rw [add_zero] at hx
  rw [← hx, smooth_gridExpectation_shift P hW hv f hf x]
  exact hbound (P.prod (gaussIncrLaw (GridEdge K) v)) (fun z => smoothGridScore W v z.2)
    (smoothGridScoreVariance K W v) (smooth_gridScoreVariance_ne_zero hK hW hv)
    (smooth_hasLaw_gridScore P K hW hv) _ hL

include hf hK hW hv in
theorem smooth_deriv_gridExpectation (x : ℝ) (hL : MemLp (f x) 2 (P.prod (gaussIncrLaw (GridEdge K)
  v))) :
    deriv (fun b => ∫ z, f b z ∂(P.prod (gaussIncrLaw (GridEdge K) v))) x = ∫ z,
      f x z * smoothGridScore W v z.2 ∂(P.prod (gaussIncrLaw (GridEdge K) v)) := by
  have hS := smooth_gridScoreVariance_ne_zero hK hW hv
  have hS' : 0 < ((smoothGridScoreVariance K W v) : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hS)
  rw [← iteratedDeriv_one]
  have hx := congrFun (iteratedDeriv_comp_const_add 1 (fun b => ∫ z, f b z ∂(P.prod (gaussIncrLaw
    (GridEdge K) v))) x) 0
  rw [add_zero] at hx
  rw [← hx, smooth_gridExpectation_shift P hW hv f hf x,
    iteratedDeriv_integral_mul_exp_gaussian (P.prod (gaussIncrLaw (GridEdge K) v)) (fun z =>
      smoothGridScore W v z.2) (smoothGridScoreVariance K W v) hS (smooth_hasLaw_gridScore P K hW
      hv) _ hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Nat.cast_one, ← Real.sqrt_eq_rpow, Polynomial.hermite_one, Polynomial.aeval_X]
  rw [mul_comm (Real.sqrt _), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hS').ne']

end FPPCurvature
