/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.ScRegDet.Holder
import LeanPool.FPPFluctuations.Lattice.ScRegDet.Power
import LeanPool.FPPFluctuations.Lattice.ScScale.Decay
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shape regularity from the scale product bound

The regularity conclusions of Theorem B in the pinned `scales.tex` (lines 595–606)
follow from the product bound by the argument on lines 638–648.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal ENNReal

private theorem scRegular_rpow_le_scaleR (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 3) {c : ℝ} (hc : 0 < c) (n₀ : ℕ)
    (hproduct : ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      a * (n : ℝ) ^ ((1 - 3 * ρ) / (4 - 6 * ρ)) ≤ scaleR μ n t := by
  obtain ⟨C, hC, hEnvelope⟩ := envelopeB_le_single μ hρ (by linarith only [hρ'])
  let d : ℝ := 4 - 6 * ρ
  have hd : 0 < d := by dsimp [d]; linarith only [hρ']
  have hcC : 0 < c / C ^ 3 := div_pos hc (pow_pos hC _)
  refine ⟨(c / C ^ 3) ^ d⁻¹, Real.rpow_pos_of_pos hcC _, max n₀ 1, ?_⟩
  intro n hn t ht
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ 1).trans hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR := (scaleR_spec μ hn₀ t).1
  obtain ⟨hle, hupper⟩ := hEnvelope t (ht.trans (by norm_num)) n hn₁
  have hcubed : envelopeB μ ρ 1 n t ^ 3 ≤ (C * (n : ℝ) ^ ρ *
      scaleR μ n t ^ (1 - 2 * ρ)) ^ 3 :=
    pow_le_pow_left₀ (hR.le.trans hle) hupper _
  have hpow : c * n ≤ (C ^ 3 * (n : ℝ) ^ (3 * ρ)) * scaleR μ n t ^ d := by
    calc
      _ ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3 :=
        hproduct n ((le_max_left n₀ 1).trans hn) t ht
      _ ≤ scaleR μ n t * (C * (n : ℝ) ^ ρ * scaleR μ n t ^ (1 - 2 * ρ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hcubed hR.le
      _ = _ := by
        rw [mul_pow, mul_pow]
        rw [show ((n : ℝ) ^ ρ) ^ 3 = (n : ℝ) ^ (3 * ρ) by
          rw [mul_comm (3 : ℝ) ρ]
          simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hn₀.le ρ 3).symm]
        rw [show (scaleR μ n t ^ (1 - 2 * ρ)) ^ 3 =
            scaleR μ n t ^ ((1 - 2 * ρ) * 3) by
          simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hR.le (1 - 2 * ρ) 3).symm]
        rw [← mul_assoc, mul_comm (scaleR μ n t), mul_assoc,
          mul_comm (scaleR μ n t) (scaleR μ n t ^ ((1 - 2 * ρ) * 3)),
          ← Real.rpow_add_one hR.ne', show (1 - 2 * ρ) * 3 + 1 = d by dsimp [d]; ring]
  have hscaled : c / C ^ 3 * (n : ℝ) ^ (1 - 3 * ρ) ≤ scaleR μ n t ^ d := by
    calc
      _ = (c * (n : ℝ)) / (C ^ 3 * (n : ℝ) ^ (3 * ρ)) := by
        rw [Real.rpow_sub hn₀, Real.rpow_one, div_mul_div_comm]
      _ ≤ _ := (div_le_iff₀ (mul_pos (pow_pos hC 3) (Real.rpow_pos_of_pos hn₀ _))).2
        (hpow.trans_eq (mul_comm _ _))
  have hroot := (Real.rpow_inv_le_iff_of_pos
    (mul_nonneg hcC.le (Real.rpow_nonneg hn₀.le _)) hR.le hd).2 hscaled
  rwa [Real.mul_rpow hcC.le (Real.rpow_nonneg hn₀.le _), ← Real.rpow_mul hn₀.le,
    ← div_eq_mul_inv] at hroot

/-- The scale product bound forces the second-difference estimate of Theorem B. -/
theorem secondDiff_le_rpow_of_atom_lt_half_of_inputs
    (h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
              ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
                c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε) := by
  let ρ : ℝ := 2 * ε / 3
  have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hε]
  have hρ' : ρ < 1 / 3 := by dsimp [ρ]; linarith only [hε']
  let d : ℝ := 4 - 6 * ρ
  have hd : 0 < d := by dsimp [d]; linarith only [hρ']
  let β : ℝ := (1 - 3 * ρ) / d
  have hβ : 0 ≤ β := div_nonneg (by linarith only [hρ']) hd.le
  have hβ' : β < 1 / 2 := (div_lt_iff₀ hd).2 (by dsimp [d]; linarith only [hρ'])
  have hβd : β * d = 1 - 3 * ρ := div_mul_cancel₀ _ hd.ne'
  have hexponent : (1 - β) / (1 - 2 * β) = 3 / 2 - ε := by
    calc
      _ = ((1 - β) * d) / ((1 - 2 * β) * d) := (mul_div_mul_right _ _ hd.ne').symm
      _ = (3 - 3 * ρ) / 2 := by
        rw [show (1 - β) * d = 3 - 3 * ρ by linarith only [hβd, show d = 4 - 6 * ρ by rfl],
          show (1 - 2 * β) * d = 2 by linarith only [hβd, show d = 4 - 6 * ρ by rfl]]
      _ = _ := by dsimp [ρ]; ring
  obtain ⟨c, hc, n₀, hproduct⟩ :=
    h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨a, ha, N, hlower⟩ := scRegular_rpow_le_scaleR μ hρ hρ' hc n₀ hproduct
  simpa only [hexponent] using secondDiff_le_rpow_of_scaleR_ge_rpow μ hβ hβ' ha N hlower

/-- The derivative of the slope cost is Hölder continuous on the slope interval of Theorem B. -/
theorem slopeCost_deriv_holder_of_atom_lt_half_of_inputs
    (h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
              ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
                c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) :
    (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
        |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε) := by
  obtain ⟨C, _, hbound⟩ := secondDiff_le_rpow_of_atom_lt_half_of_inputs
    h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ε hε hε'
  have he : 1 < (3 : ℝ) / 2 - ε := by linarith only [hε']
  refine ⟨differentiableAt_slopeCost_of_secondDiff_le_rpow μ he hbound, ?_⟩
  simpa only [show (3 : ℝ) / 2 - ε - 1 = 1 / 2 - ε by ring] using
    abs_deriv_slopeCost_sub_le_of_secondDiff_le_rpow μ he hbound

/-- The slope-chart estimates and lattice symmetries give the circle regularity of Theorem B. -/
theorem isC1HolderOnCircle_of_atom_lt_half_of_inputs
    (h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
              ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
                c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) : IsC1HolderOnCircle μ (1 / 2 - ε) := by
  obtain ⟨C, _, hbound⟩ := secondDiff_le_rpow_of_atom_lt_half_of_inputs
    h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half F hexp hatom P hP μ hμ ε hε hε'
  have he : 1 < (3 : ℝ) / 2 - ε := by linarith only [hε']
  have he' : (3 : ℝ) / 2 - ε ≤ 2 := by linarith only [hε]
  simpa only [show (3 : ℝ) / 2 - ε - 1 = 1 / 2 - ε by ring] using
    isC1HolderOnCircle_of_secondDiff_le_rpow μ (timeConstant_swap F P hP μ hμ)
      (timeConstant_refl F P hP μ hμ) he he' hbound

end FPPLattice
