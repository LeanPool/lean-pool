/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
import LeanPool.FPPFluctuations.Curvature.Lower.Iter.Decay
import LeanPool.FPPFluctuations.Curvature.Lower.Width.Useful
import LeanPool.FPPFluctuations.Curvature.Lower.Shrink.Finw08
import LeanPool.FPPFluctuations.Curvature.Upper.Smooth.Useful

/-! Unconditional exports for CC-ITER. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- `f:initial` (pl:1752–1754, proof pl:1760–1768), given the width,
shrinkage, and differentiability estimates. -/
theorem windowWidth_initial_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
      windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-(c * Real.log l ^ 3)) := by
  exact @windowWidth_initial_of_useful_of_inputs
    @windowWidth_bounds_of_useful
    @windowWidth_shrink_of_contactBound
    @secondDiff_le_rpow_and_isC1HolderOnCircle
    F _ hU P _ hP μ hμ

/-- `f:finalW` (pl:1756–1758), given the width, shrinkage, and differentiability
estimates and assuming `cts_200`. -/
theorem windowWidth_final_of_contactBound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h200 : ContactBound P μ 200) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧ ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
      windowWidth μ (deriv (slopeCost μ) s₀) l ≤ C * Real.exp (-α * l) := by
  exact @windowWidth_final_of_contactBound_of_inputs
    @windowWidth_bounds_of_useful
    @windowWidth_shrink_of_contactBound
    @secondDiff_le_rpow_and_isC1HolderOnCircle
    F _ hU P _ hP μ hμ h200

end FPPCurvature
