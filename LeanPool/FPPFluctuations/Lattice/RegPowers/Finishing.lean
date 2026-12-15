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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import LeanPool.FPPFluctuations.Lattice.RegDouble.Finishing
import LeanPool.FPPFluctuations.Lattice.RegInputs.Finishing
import LeanPool.FPPFluctuations.Lattice.RegPowers

/-! Unconditional exports for REG-POWERS. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem reg_tangent_and_scale_powers_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ p₀ P₀ β₀ β₁ c C u₀ : ℝ,
      1 < p₀ ∧ p₀ ≤ P₀ ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 1 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          let b := deriv (slopeCost μ) t
          c * secondDiff μ t u ≤ regTangent μ t b u ∧
          regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
          regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ P₀ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t) := by
  exact reg_tangent_and_scale_powers_of_atom_lt_half_of_inputs
    @exists_reg_adjacent_deriv_increments_of_atom_lt_half @reg_scaleR_bounds_wide_chart F hexp hatom
    P hP μ hμ

end FPPLattice
