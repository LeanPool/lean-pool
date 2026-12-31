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
import LeanPool.FPPFluctuations.Curvature.Lower.Clip.Gain
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Useful
import LeanPool.FPPFluctuations.Curvature.Lower.Save.Finishing

/-! Clipped gain at displaced pins (pl:1597–1614). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- `p:clipgain` (pl:1597–1614), both choices of `m`. -/
theorem pin_clip_gain_of_contactBound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let m := planarMovement movementParameter n
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        H₀ ≤ H → H ≤ ε * l →
        (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
          (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
            Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
        ∀ i a : ℤ, -l / 2 ≤ i → i ≤ -l / 4 → |(a : ℝ) - a₀| ≤ l →
          Integrable (fun ω => clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
            (pinCost n p b₀ 0 a ω).toReal) P ∧
          Integrable (fun ω => clipK H (pinCost n p b₀ i a ω).toReal
            (pinCost n p b₀ 0 a ω).toReal) P ∧
          (∫ ω, clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
              (pinCost n p b₀ 0 a ω).toReal ∂P) ≤
            (∫ ω, clipK H (pinCost n p b₀ i a ω).toReal (pinCost n p b₀ 0 a ω).toReal ∂P) - b := by
  exact pin_clip_gain_of_contactBound_of_inputs
    @common_endpoint_of_useful @move_save_growing_of_contactBound
      @move_save_constant_of_contactBound
    F hU P hP μ hμ c₀ C₀ κ hc₀ hC₀ hκ

end FPPCurvature
