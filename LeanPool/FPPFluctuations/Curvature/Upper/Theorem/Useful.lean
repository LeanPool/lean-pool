/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Upper.Theorem.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Lower.Deviation
import LeanPool.FPPFluctuations.Curvature.Upper.Posvanish.Bounded

/-! # Upper fluctuation estimates under a useful law. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

/-- **u:upper**, (u:tail) (pl:774–781). -/
theorem measure_abs_passageTime_round_sub_gt_le_envelopeB (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
          |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  exact measure_abs_passageTime_round_sub_gt_le_envelopeB_of_inputs upper_large_regime
    upper_bounded_regime
    F hF P hP μ hμ ρ hρ hρ' K

/-- **u:upper**, lattice-endpoint form: `t = y/n`. -/
theorem measure_abs_passageTime_sub_gt_le_envelopeB (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  exact measure_abs_passageTime_sub_gt_le_envelopeB_of_inputs upper_large_regime
    upper_bounded_regime
    F hF P hP μ hμ ρ hρ hρ' K

/-- **u:upper**, integrated form (proof of u:power, pl:841: "integrate (u:tail)"). -/
theorem passageTime_moments_le_envelopeB (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n →
      MemLp (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) 2 P ∧
      (∫ ω, |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)| ∂P) ≤
          C * envelopeB μ ρ 1 n ((y : ℝ) / n) ∧
      evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
          ENNReal.ofReal ((C * envelopeB μ ρ 1 n ((y : ℝ) / n)) ^ 2) := by
  exact passageTime_moments_le_envelopeB_of_inputs upper_large_regime upper_bounded_regime
    F hF P hP μ hμ ρ hρ hρ' K

/-- u:upper in the profile form used by u:tube (pl:1236: "Repeat (u:pair), (u:cap), (u:extend)
with `x = Z = 1`, using Theorem u:upper"). -/
theorem exists_upperTailProfile_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      UpperTailProfile P μ ρ D 1 (fun s => 1 * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) := by
  exact exists_upperTailProfile_of_useful_of_inputs upper_large_regime upper_bounded_regime
    F hF P hP μ hμ ρ hρ hρ'

/-- Corollary u:power (pl:832–842). -/
theorem passageTime_sd_add_mean_le_of_secondDiff_ge (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ c₀ u₀ p : ℝ) (hc₀ : 0 < c₀) (hu₀ : 0 < u₀)
    (hp : 1 < p) (hlow : ∀ u : ℝ, 0 < u → u ≤ u₀ → c₀ * u ^ p ≤ secondDiff μ t₀ u) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n →
      MemLp (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) 2 P ∧
      Real.sqrt (variance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P) +
          ((∫ ω, (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) ∂P) - n * slopeCost μ t) ≤
        C * ((n : ℝ) ^ ((p - 1) / (2 * p - 1)) + Real.sqrt (n * |t - t₀|)) := by
  exact passageTime_sd_add_mean_le_of_secondDiff_ge_of_inputs upper_large_regime
    upper_bounded_regime
    F hF P hP μ hμ t₀ c₀ u₀ p hc₀ hu₀ hp hlow K

end FPPCurvature
