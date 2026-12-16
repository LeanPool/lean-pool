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
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.IntConnectFin
import LeanPool.FPPFluctuations.Lattice.RegFlatMean
import LeanPool.FPPFluctuations.Lattice.RegInputs.Finishing

/-! Unconditional exports for REG-FLATMEAN. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology BigOperators

theorem reg_integral_flat_nonneg_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (ht : |t| ≤ 7 / 4) (a a' x : ℤ) (ha : 2 ≤
      |a' - a|) :
    0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P := by
  exact reg_integral_flat_nonneg_of_atom_lt_half_of_inputs
    @int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ t ht a a' x ha

theorem reg_integral_flat_posPart_le_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 7 / 4 → ∀ n : ℕ, N ≤ n → ∀ a a' x : ℤ, |a' - a| = n →
        (∫ ω, max 0 (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P) ≤
          C * scaleR μ n t := by
  exact reg_integral_flat_posPart_le_of_atom_lt_half_of_inputs
    @int_scaleR_growth_and_isC1HolderOnCircle @reg_scaleR_bounds_wide_chart
    @reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ

end FPPLattice
