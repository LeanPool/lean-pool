/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDeduce
public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowShape
import LeanPool.FPPFluctuations.Lattice.PowMove.Finishing
import LeanPool.FPPFluctuations.Lattice.PowObstruct.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing

/-! Unconditional exports for POW-SHAPE. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem pow_shape_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p c α C : ℝ, 2 ≤ p ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u) ∧
      IsC1HolderOnCircle μ α ∧
      (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
      (∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α) := by
  exact pow_shape_of_atom_lt_half_of_inputs @pow_contact200_of_atom_lt_half
    @pow_obstruction_of_contactBound_of_predictableCopy @isC1HolderOnCircle_of_atom_lt_half F hexp
    hatom P hP μ hμ

end FPPLattice
