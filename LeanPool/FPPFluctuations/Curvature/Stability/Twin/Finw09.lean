/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Main
import LeanPool.FPPFluctuations.Curvature.Stability.Net.Finw09

/-! The twin-crossing probability bound, pl:2933–2969. -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance
open scoped NNReal ENNReal

/-- Two edge-disjoint strip crossings confined together have small probability. -/
theorem twinEvent_le_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ c C κ : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ m : ℕ, m₀ ≤ m → ∀ n : ℕ, C * (m : ℝ) ^ 2 ≤ n → ∀ (a : ℤ) (h : ℝ),
      P (twinEvent μ t h a n m γ) ≤ ENNReal.ofReal (C * Real.exp (-(c * (m : ℝ) ^ κ))) := by
  exact twinEvent_le_of_useful_of_inputs visitSet_independent_far_of_useful F hU P hP μ hμ

end FPPCurvature
