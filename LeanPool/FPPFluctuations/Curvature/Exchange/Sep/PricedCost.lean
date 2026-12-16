/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter

/-! The walk-level identity for the encounter adapter. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The encounter adapter and the class problem assign the same value to a full walk. -/
theorem pricedCost_eq_fullValue_of_inputs
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (ht : |t| ≤ 5 / 4) (L : ℕ)
    (pr : LayerProblem) (J : Fin 2) (ω : Config 1) (W : FullWalk L pr.m) :
    pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω W.walk =
      fullValue μ t L pr (problemCls J) ω W := by
  simp only [pricedCost, reducedCost, fullValue, kernelCost,
    h_kernelPrice_eq_tangentLine F hU P hP μ hμ t ht]
  rfl


end FPPCurvature
