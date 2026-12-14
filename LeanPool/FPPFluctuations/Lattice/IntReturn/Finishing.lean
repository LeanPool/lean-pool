/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.IntChain.Event
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.Lattice.IntChain.Finishing
import LeanPool.FPPFluctuations.Lattice.IntFixedZero
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom
import LeanPool.FPPFluctuations.Lattice.IntLimitPoint.Finishing
import LeanPool.FPPFluctuations.Lattice.IntPin.Finishing
import LeanPool.FPPFluctuations.Lattice.IntReturn
import LeanPool.FPPFluctuations.Lattice.IntReturnPin.Finishing
import LeanPool.FPPFluctuations.Lattice.IntSupport.Finishing
import LeanPool.FPPFluctuations.Lattice.IntZeroInd.Finishing

/-! Unconditional exports for INT-RETURN. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem int_cheap_subseq_of_envelope_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
      ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η) := by
  exact int_cheap_subseq_of_envelope_le_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_limit_supporting_slope (fun F _ P _ => int_limit_epi_symmetries F P) @int_zero_hits_indep
    @int_limit_low_cost_chains @int_fixed_zero_of_chains @int_limit_point_integrable
    @int_pin_of_atom_lt_half @int_return_pin_profile F hexp hatom P hP μ hμ K hK n t hn ht hcmp

end FPPLattice
