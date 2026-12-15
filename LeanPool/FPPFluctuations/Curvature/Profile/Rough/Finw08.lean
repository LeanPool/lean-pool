/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.ProfileTail
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Final.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08

/-! Unconditional exports for CE-ROUGH. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- g:rootinc (pl:2565–2569), the profile `F_{N,p}` (up to the additive constant `N h(p)`)
linearly interpolated. -/
theorem profile_root_increment_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ x y : ℝ, x ≠ y → ∀ v : ℝ, 1 ≤ v →
      P {ω | v * Real.sqrt |x - y| <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  exact @profile_root_increment_of_useful_of_inputs
    @profile_hits_of_useful
    @profile_flat_of_useful
    @profile_cost_window_of_useful
    @profileE_profileK_bounds_of_useful
    @scaleR_growth
    @scaleR_envelopeB_rough_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    F _ hU P _ hP μ hμ

/-- g:holder (pl:2571–2576): Hölder quotient on an interval `[a, a + w]`. -/
theorem profile_holder_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      ∀ a w : ℝ, 0 < w → ∀ v : ℝ, 1 ≤ v →
      MeasurableSet {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ∧
      P {ω | ∃ x ∈ Set.Icc a (a + w), ∃ y ∈ Set.Icc a (a + w), x ≠ y ∧
          v * w ^ ((1 : ℝ) / 2 - α) * |x - y| ^ α <
          |linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) x -
            linInterp (fun i => (regFlat μ t (deriv (slopeCost μ) t) 0 N i ω).toReal) y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  exact @profile_holder_of_useful_of_inputs
    @profile_hits_of_useful
    @profile_flat_of_useful
    @profile_cost_window_of_useful
    @profileE_profileK_bounds_of_useful
    @scaleR_growth
    @scaleR_envelopeB_rough_of_useful
    @exists_abs_deriv_slopeCost_le_of_useful
    F _ hU P _ hP μ hμ α hα hα'

end FPPCurvature
