/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common power majorant for the conductor and prime-power errors -/

@[expose] public noncomputable section
open Finset Filter
namespace Chowla.LogWeight

variable {x q C : ℝ}

private theorem small_log (hq : 1 ≤ q) (hx : 1 ≤ x) :
    Real.log (4 * q * (x + 1 + 5)) ≤ 448 * q * x ^ (1 / 16 : ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have h₁ : 4 * q * (x + 1 + 5) ≤ 28 * q * x := by
    linarith only [mul_le_mul_of_nonneg_left hx hq₀.le]
  have h₂ : (28 * q * x) ^ (1 / 16 : ℝ) ≤ 28 * q * x ^ (1 / 16 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hx₀.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)) (by positivity)
  exact (Real.log_le_log (by positivity) h₁).trans
    ((Real.log_le_rpow_div (by positivity) (by norm_num : (0 : ℝ) < 1 / 16)).trans
      (by linarith only [h₂]))

theorem scale_error (hC : 0 < C) (hq : 1 ≤ q) (hx : 1 ≤ x) :
    C / (1 / 8 : ℝ) ^ 2 * (x + 1) ^ (1 / 2 + 1 / 8 : ℝ) *
      Real.log (4 * q * (x + 1 + 5)) * Real.log (x + 1 + 5) ≤
      30000000 * C * q ^ 2 * x ^ (3 / 4 : ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have h₁ := small_log hq hx
  have h₂ : Real.log (x + 1 + 5) ≤ 448 * q * x ^ (1 / 16 : ℝ) :=
    (Real.log_le_log (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 4 * q))).trans h₁
  have h₃ : (x + 1) ^ (1 / 2 + 1 / 8 : ℝ) ≤ 2 * x ^ (5 / 8 : ℝ) := by
    rw [show (1 / 2 + 1 / 8 : ℝ) = 5 / 8 by norm_num]
    refine (Real.rpow_le_rpow (by positivity) (show x + 1 ≤ 2 * x by linarith) (by norm_num)).trans
      ?_
    rw [Real.mul_rpow (by norm_num) hx₀.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  have h₄ : 0 ≤ Real.log (x + 1 + 5) := Real.log_nonneg (by linarith)
  have h₅ : 0 ≤ Real.log (4 * q * (x + 1 + 5)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  calc
    _ ≤ C / (1 / 8 : ℝ) ^ 2 * (2 * x ^ (5 / 8 : ℝ)) *
        (448 * q * x ^ (1 / 16 : ℝ)) * (448 * q * x ^ (1 / 16 : ℝ)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity))
        h₁ h₅ (by positivity)) h₂ h₄ (by positivity)
    _ = 25690112 * C * q ^ 2 * (x ^ (5 / 8 : ℝ) * x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀,
        show (5 / 8 + 1 / 16 + 1 / 16 : ℝ) = 3 / 4 by norm_num]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hC.le) (sq_nonneg _)) (by positivity)

theorem prime_power_error (hq : 1 ≤ q) (hx : 1 ≤ x) :
    4 * Real.sqrt x * Real.log x ≤ 16 * q ^ 2 * x ^ (3 / 4 : ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ 4 * Real.sqrt x * (x ^ (1 / 4 : ℝ) / (1 / 4)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx₀.le (by norm_num)) (by positivity)
    _ = 16 * x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add hx₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hq)) (by positivity)

end Chowla.LogWeight
