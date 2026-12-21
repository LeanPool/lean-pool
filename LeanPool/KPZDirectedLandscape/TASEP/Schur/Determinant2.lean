/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import LeanPool.KPZDirectedLandscape.TASEP.Schur.Determinant
import Mathlib.Probability.ConditionalProbability

/-! Nonsingularity of the full block matrix from that of the diagonal block and complement. -/

public section

namespace KPZDirectedLandscape.TASEP

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

open Classical in
/-- Nonsingularity of `D` and the signed Schur complement implies nonsingularity of the full block.
-/
theorem det_schur_fromBlocks_ne_zero {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix β β ℝ) (B : Matrix β γ ℝ) (C : Matrix γ β ℝ) (D : Matrix γ γ ℝ)
    (hD : D.det ≠ 0) (hM : ((B * D⁻¹) * C - A).det ≠ 0) :
    (Matrix.fromBlocks A B C D).det ≠ 0 := by
  rw [det_schur_fromBlocks_eq_det_mul_det_neg A B C D hD, Matrix.det_neg]
  exact mul_ne_zero hD (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hM)

end KPZDirectedLandscape.TASEP
