/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Main
import LeanPool.FPPFluctuations.Curvature.Lower.Iter.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Width.Useful
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful

/-! Unconditional exports for CC-ANGLE. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- `f:shape`, "in particular": strict convexity of the unit ball (pl:1636, 1768). -/
theorem strictConvex_timeConstant_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1} := by
  exact @strictConvex_timeConstant_of_useful_of_inputs
    @windowWidth_initial_of_useful
    @windowWidth_bounds_of_useful
    @secondDiff_le_rpow_and_isC1HolderOnCircle
    F _ hU P _ hP μ hμ

/-- The bounded-slope remark after `f:shape` (pl:1806). -/
theorem exists_abs_deriv_slopeCost_le_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (T : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, |t| ≤ T →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ := by
  exact @exists_abs_deriv_slopeCost_le_of_useful_of_inputs
    @windowWidth_initial_of_useful
    @windowWidth_bounds_of_useful
    @secondDiff_le_rpow_and_isC1HolderOnCircle
    F _ hU P _ hP μ hμ T

/-- `f:angle` (pl:1768–1776). -/
theorem direction_le_log_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ γ K : ℝ, 0 < γ → 0 < K →
      ∀ᶠ s : ℝ in atTop, ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
        μ.val e - fderiv ℝ (fun z => μ.val z) e' e ≤ s ^ (-γ) → ‖e - e'‖ ≤ (Real.log s) ^ (-K) := by
  exact @direction_le_log_of_useful_of_inputs
    @windowWidth_initial_of_useful
    @windowWidth_bounds_of_useful
    @secondDiff_le_rpow_and_isC1HolderOnCircle
    F _ hU P _ hP μ hμ

end FPPCurvature
