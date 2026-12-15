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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Window
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Windows.Local
import LeanPool.FPPFluctuations.Curvature.Lower.Shape.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08

/-! Unconditional exports for CE-COST. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- g:cost: g:below and g:above (pl:2467–2475), on the time window `[a, a + 8s]`, reference line
of slope `t` through `(0, h)`; the inequalities hold almost surely (ruling D-28.1). -/
theorem profile_cost_window_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
      ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
        (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
        ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
          s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
          (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
              C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
          (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
            (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
            (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
              (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t) := by
  exact @profile_cost_window_of_useful_of_inputs
    @profileE_profileK_bounds_of_useful
    @profileK_lipschitz_of_useful
    @tangent_secondDiff_scaleR_powers_of_useful
    @measure_stripTime_sub_passageTime_stretched_of_useful
    @scaleR_growth
    @width_bounds_and_abs_symmSecant_sub_le
    @measure_pair_tail_of_abs_le
    @measure_free_connect_of_abs_le
    @slopeCost_power_of_useful
    @strictConvex_timeConstant_of_useful
    F _ hU P _ hP μ hμ

end FPPCurvature
