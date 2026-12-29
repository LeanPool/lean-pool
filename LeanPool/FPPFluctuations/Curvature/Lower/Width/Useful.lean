/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Width.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful

/-! # Derivative window bounds under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- `f:West`, `f:widthbd` (pl:1680–1694). -/
theorem windowWidth_bounds_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
      let q := deriv (slopeCost μ) s₀
      ∀ l : ℝ, l₀ ≤ l →
        (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
        BddBelow (derivWindow μ q l) ∧
        deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
        deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
        (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
        c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
        windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
        ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
          windowWidth μ q l ≤ windowWidth μ q l' ∧
          windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l' := by
  exact windowWidth_bounds_of_useful_of_inputs secondDiff_le_rpow_and_isC1HolderOnCircle
    exists_abs_deriv_slopeCost_le_vertical
    F hU P hP μ hμ

end FPPCurvature
