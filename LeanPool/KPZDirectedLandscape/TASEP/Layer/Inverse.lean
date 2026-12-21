/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Probability.ConditionalProbability

/-! The finite geometric sum gives a right inverse and certifies nonsingularity. -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- Multiplying the geometric sum on the left by `1 - W` cancels the positive powers
when the final power vanishes. -/
theorem forward_matrix_mul_geom_sum {γ : Type*} [Fintype γ] [DecidableEq γ]
    (W : Matrix γ γ ℝ) (r : ℕ) (hpow : W ^ r = 0) :
    (1 - W) * (∑ k ∈ Finset.range r, W ^ k) = 1 := by
  rw [mul_neg_geom_sum, hpow, sub_zero]

open Classical in
/-- A right inverse over the real numbers implies a nonzero determinant. -/
theorem forward_matrix_det_ne_zero_of_pow_eq_zero {γ : Type*} [Fintype γ] [DecidableEq γ]
    (W : Matrix γ γ ℝ) (r : ℕ) (hpow : W ^ r = 0) : (1 - W).det ≠ 0 := by
  have hdet := congrArg Matrix.det (forward_matrix_mul_geom_sum W r hpow)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro hzero
  rw [hzero, zero_mul] at hdet
  exact zero_ne_one hdet

end KPZDirectedLandscape.TASEP
