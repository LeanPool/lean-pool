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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPFluctuations.Lattice.Central
import LeanPool.FPPFluctuations.Lattice.Tails.Block

/-!
# Unconditional aperture tails

The uniform central aperture bound supplies the input to the point-to-point and
real block-scale tail estimates.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory
open scoped NNReal ENNReal

/-- The point-to-point aperture tail under the local slope bounds. -/
theorem exists_measure_abs_passageTime_sub_gt_le_of_bounds (F : Measure ℝ≥0) [IsProbabilityMeasure
  F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * ((n : ℝ) ^ ((1 : ℝ) / 3) * x +
            (n : ℝ) ^ ((8 : ℝ) / 15) * |(y : ℝ) / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) :=
  exists_measure_abs_passageTime_sub_gt_le_of_bounds_of_inputs
    bddAbove_apertureA_of_bounds F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG

/-- The block-scale two-sided tail (bigtail). The scale s need not be integral. -/
theorem exists_measure_abs_passageTime_sub_gt_le_block (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧ ∀ (n : ℕ) (y : ℤ),
      1 ≤ n → |(y : ℝ)| ≤ 2 * n →
      ∀ s : ℝ, s₀ ≤ s → s ≤ n → |(y : ℝ) / n - t₀| ≤ s ^ (-(1 : ℝ) / 3) →
        P {ω | C * ((n : ℝ) / s) * s ^ ((1 : ℝ) / 3) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((n : ℝ) / s)))) :=
  exists_measure_abs_passageTime_sub_gt_le_block_of_inputs
    bddAbove_apertureA_of_bounds F hexp hatom P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG

end FPPLattice
