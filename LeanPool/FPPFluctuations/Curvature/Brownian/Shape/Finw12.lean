/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanPool.FPPFluctuations.Curvature.Brownian.Shape.Main
import LeanPool.FPPFluctuations.Curvature.Brownian.Iterate.Finw12

/-! Unconditional slopeCost contDiff two of useful. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The shape result of j:iterate (pl:3316–3324): `g ∈ C²(ℝ)`, `g''(t) = 1/A₀(g'(t))` on
`[-1,1]`, bounds and Hölder continuity. -/
theorem slopeCost_contDiff_two_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ContDiff ℝ 2 (slopeCost μ) ∧
    (∀ t : ℝ, |t| ≤ 1 →
      iteratedDeriv 2 (slopeCost μ) t = 1 / dualCurv μ (deriv (slopeCost μ) t)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 (slopeCost μ) t ∧
        iteratedDeriv 2 (slopeCost μ) t ≤ C) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ (iteratedDeriv 2 (slopeCost μ)) (Set.Icc (-1) 1) := by
  exact slopeCost_contDiff_two_of_useful_of_inputs dualSecondDiff_tendsto_of_useful F hU P hP μ hμ

end FPPCurvature
