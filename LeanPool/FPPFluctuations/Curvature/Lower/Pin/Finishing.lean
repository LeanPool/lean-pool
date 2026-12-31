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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Lower.Pin.Small
import LeanPool.FPPFluctuations.Curvature.Lower.Clip.Finishing

/-! The small-pin bound under a contact bound (pl:1549–1560, 1596–1626). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- `p:small` (pl:1549–1560, proof pl:1596–1626), both choices of `m`. -/
theorem pin_small_of_contactBound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ c : ℝ, 0 < c ∧ ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        H₀ ≤ H → H ≤ ε * l →
        (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
          (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
            Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
        c * l / (planarMovement movementParameter n : ℝ) ≤ H ^ 2 := by
  exact pin_small_of_contactBound_of_inputs
    @pin_clip_gain_of_contactBound
    F hU P hP μ hμ c₀ C₀ κ hc₀ hC₀ hκ

end FPPCurvature
