/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Brownian.BM.Main
import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Finw12
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.ProfileMatch

/-! Unconditional dualProfileH sub jGauss of useful. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- j:BM, j:compare (pl:3220–3241): a common Brownian comparison, `0 < c ≤ κ ≤ C`. -/
theorem dualProfileH_sub_jGauss_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ χ c C : ℝ, 0 < χ ∧ 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∃ κ : ℝ, c ≤ κ ∧ κ ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 →
        |dualProfileH μ (k ^ 20) t x -
            jGauss μ P (k ^ 20) t (Real.sqrt (2 * κ)) ((k : ℝ) ^ 20) x| ≤
          C * ((k : ℝ) ^ 20) ^ (-χ) := by
  exact dualProfileH_sub_jGauss_of_useful_of_inputs
    minima_gauss_compare_of_useful dualProfileH_sub_jProfileAvg_of_useful
    F hU P hP μ hμ

end FPPCurvature
