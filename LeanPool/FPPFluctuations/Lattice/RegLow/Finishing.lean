/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.L1Norm
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.RegStop
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.RegLocal.Finishing
import LeanPool.FPPFluctuations.Lattice.RegLow

/-! Unconditional exports for REG-LOW. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem reg_measure_low_le_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
      let b := deriv (slopeCost μ) t
      let q := scaleR μ s t
      (∀ k : ℕ, 1 ≤ k → k ≤ s →
        P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * k))) ∧
        P (regLowTerminalFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * k)))) ∧
      (∀ v : ℝ, 1 ≤ v →
        P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
        P (regLowTerminalFailure μ t b s h (c₂ / q) (C * v * q)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * v)))) := by
  exact reg_measure_low_le_of_atom_lt_half_of_inputs
    @reg_measure_cheap_witness_le_of_atom_lt_half @int_scaleR_growth_and_isC1HolderOnCircle F hexp
    hatom P hP μ hμ

end FPPLattice
