/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegDouble.Measure
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegDouble
import LeanPool.FPPFluctuations.Lattice.RegFlatMean.Finishing
import LeanPool.FPPFluctuations.Lattice.RegInputs.Finishing

/-! Unconditional exports for REG-DOUBLE. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem reg_deriv_short_mass_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ δ C u₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
        let b := deriv (slopeCost μ)
        b t - b (t - δ * u) ≤ C * (b (t + u) - b t) ∧
        b (t + δ * u) - b t ≤ C * (b t - b (t - u)) := by
  exact reg_deriv_short_mass_of_atom_lt_half_of_inputs
    @reg_scaleR_bounds_wide_chart @reg_passageTime_scaleR_bounds_wide_chart
    @reg_integral_flat_nonneg_of_atom_lt_half @reg_integral_flat_posPart_le_of_atom_lt_half F hexp
    hatom P hP μ hμ

theorem exists_reg_adjacent_deriv_increments_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    Differentiable ℝ (slopeCost μ) ∧ Continuous (deriv (slopeCost μ)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      let b := deriv (slopeCost μ)
      0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
      b t - b (t - u) ≤ C * (b (t + u) - b t) ∧
      b (t + u) - b t ≤ C * (b t - b (t - u)) := by
  exact exists_reg_adjacent_deriv_increments_of_atom_lt_half_of_inputs
    @reg_scaleR_bounds_wide_chart @reg_passageTime_scaleR_bounds_wide_chart
    @reg_integral_flat_nonneg_of_atom_lt_half @reg_integral_flat_posPart_le_of_atom_lt_half F hexp
    hatom P hP μ hμ

end FPPLattice
