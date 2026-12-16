/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Ratio
import LeanPool.FPPFluctuations.Curvature.Profile.Scale.Finw08
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Main
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CF-CONTROL. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Unconditional form of `scaleW_ratio_of_useful_of_inputs`. -/
theorem scaleW_ratio_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
      scaleW μ s t ≤ C * (s / l) ^ (1 - η) * scaleW μ l t := by
  exact @scaleW_ratio_of_useful_of_inputs
    @tangent_secondDiff_scaleR_powers_of_useful
    F _ hU P _ hP μ hμ

/-- Uniform position, subwalk, and modulus control from the all-walk estimate and scale growth. -/
theorem visitControl_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (a : ℤ) (h : ℝ) (n M : ℕ), 2 ≤ M → M ≤ n →
      ∀ H : ℝ, 1 ≤ H →
      P (visitControlEvent μ t h a n M H C)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * H))) := by
  exact @visitControl_of_useful_of_inputs
    @allwalk_reducedCost_lower_of_useful
    @scaleR_growth
    F _ hU P _ hP μ hμ

end FPPCurvature
