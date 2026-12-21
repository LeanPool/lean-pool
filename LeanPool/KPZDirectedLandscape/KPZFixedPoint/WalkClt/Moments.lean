/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The mean, second moment and fourth-moment integrability of the centered geometric law. -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem half_norm_lt_one : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num

private theorem integrable_centeredStep_pow (k : ℕ) :
    Integrable (fun j => centeredStep j ^ k) geometricStep := by
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  have hw (j : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
  simp only [ENNReal.toReal_ofReal (hw _)]
  have h : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j + (j : ℝ) ^ k * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_norm_lt_one half_norm_lt_one).add
      (summable_pow_mul_geometric_of_norm_lt_one k half_norm_lt_one)
  apply (h.mul_left (1 / 2)).of_nonneg_of_le (fun _ => by positivity)
  intro j
  have hb : ‖centeredStep j‖ ^ k ≤ 1 + (j : ℝ) ^ k := by
    cases j with
    | zero => simp [centeredStep]
    | succ j =>
      have hj : (1 : ℝ) ≤ (j.succ : ℝ) := by exact_mod_cast Nat.succ_pos j
      have habs : ‖centeredStep j.succ‖ ≤ (j.succ : ℝ) := by
        rw [Real.norm_eq_abs, abs_le]
        dsimp only [centeredStep]
        constructor <;> linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) habs _).trans (le_add_of_nonneg_left zero_le_one)
  rw [norm_pow, pow_succ']
  convert mul_le_mul_of_nonneg_left hb (show 0 ≤ (1 / 2 : ℝ) * (1 / 2) ^ j by positivity)
    using 1
  ring

private theorem centeredStep_sum :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * centeredStep j) 0 := by
  have h₀ := hasSum_geometric_two
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one half_norm_lt_one
  have h := (h₀.sub h₁).mul_left (1 / 2 : ℝ)
  norm_num at h
  refine h.congr_fun fun j => ?_
  simp only [centeredStep, pow_succ']
  ring

private theorem centeredStep_sq_sum :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * centeredStep j ^ 2) 2 := by
  have h₀ := hasSum_geometric_two
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one half_norm_lt_one
  have h₂ := hasSum_sq_mul_geometric_of_norm_lt_one half_norm_lt_one
  have h := ((h₀.sub (h₁.mul_left 2)).add h₂).mul_left (1 / 2 : ℝ)
  norm_num at h
  refine h.congr_fun fun j => ?_
  simp only [centeredStep, pow_succ']
  ring

theorem geometricStep_moments :
    IsProbabilityMeasure geometricStep ∧
    (∀ j : ℕ, geometricStep.real {j} = TASEP.qPower 1 0 (-((j : ℤ) + 1))) ∧
    Integrable centeredStep geometricStep ∧ (∫ j, centeredStep j ∂geometricStep) = 0 ∧
    Integrable (fun j => centeredStep j ^ 2) geometricStep ∧
    (∫ j, centeredStep j ^ 2 ∂geometricStep) = 2 ∧
    Integrable (fun j => centeredStep j ^ 4) geometricStep := by
  have h₁ : Integrable centeredStep geometricStep := by
    simpa only [pow_one] using integrable_centeredStep_pow 1
  have h₂ := integrable_centeredStep_pow 2
  refine ⟨inferInstance, ?_, h₁, ?_, h₂, ?_, integrable_centeredStep_pow 4⟩
  · intro j
    rw [geometricStep_real_singleton, TASEP.qPower_one, ite_eq_left (by omega), sub_zero,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      one_div, inv_pow]
  · simpa only [integral_countable h₁, geometricStep_real_singleton, smul_eq_mul] using
      centeredStep_sum.tsum_eq
  · simpa only [integral_countable h₂, geometricStep_real_singleton, smul_eq_mul] using
      centeredStep_sq_sum.tsum_eq

end KPZDirectedLandscape.KPZFixedPoint
