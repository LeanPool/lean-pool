/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.ScaleBound
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CG-LABELS. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- (CG-LABELS) The polylog bound of i:det. -/
theorem one_add_lagWindow_sq_div_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ B₀ : ℝ, 0 ≤ B₀ →
      1 + 4 * lagWindow μ t B₀ (k ^ 20) ((k ^ 19)) ^ 2 / respShift μ k t ≤
        9 * Real.log ((k : ℝ) ^ 20) ^ (2 * B₀) := by
  exact @one_add_lagWindow_sq_div_le_of_inputs
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
