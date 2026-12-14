/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Order.Filter.AtTopBot.Basic
import LeanPool.FPPFluctuations.Lattice.IntCompare
import LeanPool.FPPFluctuations.Lattice.IntCuts.Finishing
import LeanPool.FPPFluctuations.Lattice.IntLocalTestsFin
import LeanPool.FPPFluctuations.Lattice.IntReturn.Finishing
import LeanPool.FPPFluctuations.Lattice.ScMain.Finishing
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing

/-! Unconditional exports for INT-COMPARE. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem int_envelope_le_scaleR
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤
        C * scaleR μ s t := by
  exact int_envelope_le_scaleR_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half
    @secondDiff_le_rpow_of_atom_lt_half @int_cheap_subseq_of_envelope_le @int_measure_good_cuts
    @int_local_variance_tests F hexp hatom P hP μ hμ

end FPPLattice
