/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Lower.Obst.Obstruction
import LeanPool.FPPFluctuations.Curvature.Lower.Pin.Finishing
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Useful
import LeanPool.FPPFluctuations.Curvature.Lower.Two.Finw08

/-! Unconditional exports for CC-OBST. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- `f:obst` / `f:obstruction` (pl:1661–1679), both choices of `m`. -/
theorem obstruction_of_contactBound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ T : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) (hT : 0 < T) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t w : ℝ,
        |t| ≤ T → (n : ℝ) ^ c₀ ≤ w → w ≤ C₀ * n →
        |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 2 * κ →
        |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ →
        c * w / (planarMovement movementParameter n : ℝ) ≤ powErrorScale μ n t w ^ 2 := by
  exact @obstruction_of_contactBound_of_inputs
    @pin_small_of_contactBound
    @common_endpoint_of_useful
    @integral_abs_stripTime_sub_tangent_le
    F _ hU P _ hP μ hμ c₀ C₀ κ T hc₀ hC₀ hκ hT

end FPPCurvature
