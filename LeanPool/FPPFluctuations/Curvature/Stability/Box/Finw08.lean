/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Curvature.Stability.Box.Main
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CF-BOX. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- The box saving follows from compact costs, trial savings, visit control, and scale growth. -/
theorem boxEvent_prob_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L₀ pstar : ℝ, B + 3 < L₀ ∧ 0 < pstar ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a : ℤ) (h : ℝ),
      ENNReal.ofReal pstar ≤ P (boxEvent μ t h (fun _ _ _ => True) B L₀ l a l') := by
  exact @boxEvent_prob_of_useful_of_inputs
    @profile_compact_of_useful
    @profile_trial_of_useful
    @visitControl_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ B hB

end FPPCurvature
