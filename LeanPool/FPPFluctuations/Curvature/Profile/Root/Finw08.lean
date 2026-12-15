/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Hits
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Flat
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Finw08

/-! Unconditional exports for CE-ROOT. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- g:root / g:hits (pl:2510–2518), with `p = g'(t)`: tilted strip minimizers from `(0,0)`, strip
geodesics and plane geodesics to `(N, [N t])`. -/
theorem profile_hits_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ s : ℝ, 1 ≤ s → s ≤ N → ∀ B : ℝ, 1 ≤ B →
      P {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
          ((IsStripWalk 0 N π ∧ (walkCost ω π : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (vtx N
          j) =
              (regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal) ∨
            (2 ≤ N ∧ j = round ((N : ℝ) * t) ∧ IsStripWalk 0 N π ∧
              ((walkCost ω π : ℝ≥0) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N j)) ∨
            (j = round ((N : ℝ) * t) ∧ walkCost ω π = passageTime ω (vtx 0 0) (vtx N j))) ∧
          ∃ z ∈ π.support, s ≤ z.1 ∧ (z.1 : ℝ) ≤ min (2 * s) N ∧
            B * scaleW μ s t < |lineOffset t 0 z|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))) := by
  exact @profile_hits_of_useful_of_inputs
    @allwalk_reducedCost_lower_of_useful
    @profile_compact_of_useful
    @scaleR_growth
    @strictConvex_timeConstant_of_useful
    @scaleU_shrink_of_useful
    @slopeCost_jensen_gap_of_useful
    @tangent_secondDiff_scaleR_powers_of_useful
    @profileE_profileK_bounds_of_useful
    @profile_cost_window_of_useful
    F _ hU P _ hP μ hμ

/-- g:flat (pl:2520–2522): `F_{N,p}(0) − N h(p) = X_N` at `p = g'(t)`. -/
theorem profile_flat_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ B : ℝ, 1 ≤ B →
      P {ω | B * scaleR μ N t < |(regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω).toReal|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * B ^ θ))) := by
  exact @profile_flat_of_useful_of_inputs
    @many_reducedCost_lower_of_useful
    @profile_compact_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
