/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant

/-! Constant-movement pinning under usefulness (pl:1549–1560, pl:2125). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

/-- The constant-movement pinning bound with the fixed movement absorbed in the coefficient. -/
theorem pin_small_of_useful_of_inputs
    (h_contactBound_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (a : ℝ) (_ha : 0 < a),
        ContactBound P μ a)
    (h_pin_small_of_contactBound : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
          (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
          ContactBound P μ a →
          ∃ c : ℝ, 0 < c ∧ ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
            (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
            |p| ≤ μ.val (pt2 0 1) - 2 * κ →
            (∀ y : ℝ, |y - a₀| ≤ 3 * l →
              |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
            H₀ ≤ H → H ≤ ε * l →
            (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
              (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
                Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
            c * l / (planarMovement movementParameter n : ℝ) ≤ H ^ 2)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        H₀ ≤ H → H ≤ ε * l →
        (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
          (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
            Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
        c * l ≤ H ^ 2 := by
  have hcontact := h_contactBound_of_useful F hU P hP μ hμ 200 (by norm_num)
  obtain ⟨m₀, hm₀, hpin⟩ := h_pin_small_of_contactBound F hU P hP μ hμ c₀ C₀ κ hc₀ hC₀ hκ
  obtain ⟨c, hc, H₀, ε, hH₀, hε, n₀, hpin⟩ :=
    hpin 200 (some m₀) ⟨rfl, le_rfl⟩ hcontact
  have hm₀pos : 0 < (m₀ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm₀)
  refine ⟨c / (m₀ : ℝ), div_pos hc hm₀pos, H₀, ε, hH₀, hε, n₀, ?_⟩
  intro n hn l a₀ p b₀ H hl hln ha₀ hp hderiv hlarge hsmall hprob
  have h := hpin n hn l a₀ p b₀ H hl hln ha₀ hp hderiv hlarge hsmall hprob
  change c * l / (m₀ : ℝ) ≤ H ^ 2 at h
  rwa [div_mul_eq_mul_div]

end FPPCurvature

end
