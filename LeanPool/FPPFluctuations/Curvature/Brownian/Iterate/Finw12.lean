/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Defs
public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Limit
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Finw12
import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Main

/-! Unconditional dualSecondDiff tendsto of useful. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- j:iterate, first part (pl:3286–3315): second differences of the dual converge at a power rate
to a limit bounded above and away from zero. -/
theorem dualSecondDiff_tendsto_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ b₀ c C l₀ : ℝ, 0 < b₀ ∧ 0 < c ∧ 0 < C ∧ 0 < l₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
      c ≤ dualCurv μ (deriv (slopeCost μ) t) ∧ dualCurv μ (deriv (slopeCost μ) t) ≤ C ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        |dualSecondDiff μ (deriv (slopeCost μ) t) l - dualCurv μ (deriv (slopeCost μ) t)| ≤
          C * l ^ b₀ := by
  exact dualSecondDiff_tendsto_of_useful_of_inputs
    dualProfileH_sub_jGauss_of_useful jGauss_curv_of_useful
    F hU P hP μ hμ

end FPPCurvature
