/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Abel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformity in the lower endpoint, modulus and frequency -/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {C X s : ℝ}

/-- A single threshold independent of the interval and the character. -/
structure Large (C X : ℝ) : Prop where
  base : 1 ≤ X
  log : 10 ≤ Real.log X
  saving : 224 * C ≤ (Real.log X) ^ (47 / 100 : ℝ)

theorem eventually_large (C : ℝ) : ∀ᶠ X : ℝ in atTop, Large C X := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 100)).comp
    Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 10), h.eventually (eventually_ge_atTop (224 * C))] with X hx hl hs
  exact ⟨hx, hl, hs⟩

theorem Large.loss (h : Large C X)
    (hq : (q : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ)) (hs : |s| ≤ (Real.log X) ^ (1 / 100 : ℝ)) :
    4 * (28 * (C * q ^ 2) * (1+|s|)) * (Real.log X) ^ (1 / 2 : ℝ) ≤ Real.log X := by
  let l := Real.log X
  have hl : 1 ≤ l := (show (1 : ℝ) ≤ 10 by norm_num).trans h.log
  have hp := zero_lt_one.trans_le hl
  have h₁ : 1+|s| ≤ 2 * l ^ (1 / 100 : ℝ) :=
    (add_le_add (Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1 / 100)) hs).trans_eq (by ring)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2)
    h₁ (by positivity) (by positivity)
  calc
    _ = (224 * C) * ((q : ℝ) ^ 2 * (1+|s|)) * l ^ (1 / 2 : ℝ) / 2 := by unfold l; ring
    _ ≤ l ^ (47 / 100 : ℝ) * ((l ^ (1 / 100 : ℝ)) ^ 2 * (2 * l ^ (1 / 100 : ℝ))) * l ^
      (1 / 2 : ℝ) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul h.saving h₂ (by positivity) (by positivity)) (by positivity)) (by norm_num)
    _ = l ^ (47 / 100 : ℝ) * l ^ (1 / 100 : ℝ) * l ^ (1 / 100 : ℝ) * l ^ (1 / 100 : ℝ) * l ^
      (1 / 2 : ℝ) := by ring
    _ = l := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp,
        show (47 / 100 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

theorem Large.interval (h : Large C X)
    (hsave : Saving χ c (C * q ^ 2))
    (hq : (q : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ)) (hs : |s| ≤ (Real.log X) ^ (1 / 100 : ℝ))
    {a b : ℕ} (ha : 1 ≤ a) (hb : Real.log X ≤ 4 * Real.log b) :
    ‖∑ n ∈ Icc a b, sequence χ s n‖ ≤ (b : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by
  have hl : 0 < Real.log X := (by norm_num : (0 : ℝ)<10).trans_le h.log
  by_cases hab : a ≤ b
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hl
    have h₁ := hsave.log_bound s ha hab
    have h₂ := mul_le_mul_of_nonneg_right (h.loss hq hs) (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    have h₃ := mul_le_mul_of_nonneg_right hb (norm_nonneg (∑ n ∈ Icc a b, sequence χ s n))
    have h₄ : 0 ≤ (Real.log X) ^ (1 / 2 : ℝ) := by positivity
    linarith only [h₂, mul_le_mul_of_nonneg_right h₁ h₄, mul_le_mul_of_nonneg_right h₃ h₄]
  rw [Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty, norm_zero]
  positivity

end Chowla.LogWeight
