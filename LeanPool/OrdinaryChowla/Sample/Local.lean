/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Loss
public import LeanPool.OrdinaryChowla.Sample.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Estimates for the three errors of a single stage -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem late_denom : (u Q * log (u Q)) ^ 4 ≤ u Q ^ 5 := by
  have h : log (u Q) ^ 4 ≤ u Q := by
    linarith only [a.small_pow (show 4 ≤ 12 by decide), a.hu]
  have hu := a.uq
  rw [mul_pow, pow_succ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem beta_late : beta Q ≤ (late Q) ^ 2 := by
  have hw := a.wq
  have hu := a.uq
  have h₁ : (1 : ℝ) / 2 ≤ log 2 := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : u Q ^ 5 ≤ ((2 : ℝ) ^ k Q) ^ 2 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, log_pow,
      Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [klo Q, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (k Q))]
  have h₃ : (u Q * log (u Q)) ^ 2 ≤ (2 : ℝ) ^ k Q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul]
    exact a.late_denom.trans h₂
  rw [beta, late, one_div, inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h₃

omit a in theorem beta_le (Q : ℕ) : beta Q ≤ 1 := by
  rw [beta, ← one_div]
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

omit a in theorem exp_error {x y : ℝ} (hx : 0 ≤ x) (h : 2 * x ≤ y) (hy : y ≤ 1) :
    exp x - 1 ≤ y := by
  have h₁ := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at h₂
  have h₃ : exp x ≤ 2 := by
    linarith only [h₂, mul_le_mul_of_nonneg_right (h.trans hy) (exp_pos x).le]
  linarith only [h₂, h, mul_le_mul_of_nonneg_left h₃ hx]

theorem slack_le (j : ℕ) : slack Q j ≤ 1 := by
  have h : early Q ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ a.w1)
  unfold slack
  split
  · exact h
  · exact a.late_early.trans h

theorem v_cost (j : ℕ) : 16 * k Q ≤ slack Q j ^ 4 * v Q (j * k Q) := by
  have hw := a.wq
  have hu := a.uq
  have hk : 0 < k Q := a.k_pos
  unfold slack v
  by_cases hj : j < h Q
  · rw [ite_eq_left hj, ite_eq_left (Nat.mul_lt_mul_of_pos_right hj hk), early]
    calc
      _ ≤ log (u Q) ^ 2 := by
        linarith only [a.khi, mul_le_mul_of_nonneg_right a.hw hw.le, hw]
      _ = _ := by field_simp
  · have h₁ : ¬j * k Q < h Q * k Q :=
      not_lt_of_ge (Nat.mul_le_mul_right _ (le_of_not_gt hj))
    rw [ite_eq_right hj, ite_eq_right h₁, late, div_pow, one_pow, div_mul_eq_mul_div,
      one_mul, le_div_iff₀ (by positivity)]
    have h₂ : 16 * k Q ≤ u Q := by linarith only [a.khi, a.small₁, hw]
    apply (mul_le_mul h₂ a.late_denom (by positivity) hu.le).trans
    rw [← pow_succ']
    exact pow_le_pow_left₀ hu.le a.nlo _

theorem v_error (j : ℕ) : exp (8 * k Q / v Q (j * k Q)) - 1 ≤ slack Q j ^ 4 := by
  have hv : 0 < v Q (j * k Q) := zero_lt_one.trans_le (a.v_lo _)
  apply exp_error (by positivity) _ (pow_le_one₀ (a.slack_pos j).le (a.slack_le j))
  rw [← mul_div_assoc, div_le_iff₀ hv]
  linarith only [a.v_cost j]

theorem info (j : ℕ) : 8 * (L Q * beta Q * rho Q j * R Q j / theta Q j) ≤ late Q ^ 4 := by
  have ht := theta_pos Q j
  have hp := rho_pos Q j
  have hr := R_pos Q j
  have hu := a.uq
  have hw := a.wq
  have h₁ : 16 * rho Q j * R Q j * u Q ^ 5 ≤ theta Q j := by
    rw [← log_le_log_iff (by positivity) ht, log_mul (by positivity) (by positivity),
      log_mul (by positivity) hr.ne', log_mul (by norm_num) hp.ne', log_pow, Nat.cast_ofNat,
      rho, theta, log_exp, log_exp]
    linarith only [a.hu, a.ug j, a.log_R j, a.small₁, hw,
      log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)]
  have h₂ : 8 * (L Q * beta Q) ≤ 16 := by
    linarith only [mul_le_mul a.L_le (beta_le Q) (beta_pos Q).le (by norm_num)]
  rw [late, div_pow, one_pow, ← mul_div_assoc, div_le_div_iff₀ ht (by positivity), one_mul]
  apply le_trans _ h₁
  have h₃ := mul_le_mul h₂ a.late_denom (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos hp hr).le]

omit a in theorem root_loss {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 4) : √(√x) ≤ y := by
  rw [Real.sqrt_le_iff, Real.sqrt_le_iff, ← pow_mul]
  exact ⟨hy, sq_nonneg _, h⟩

theorem recurrence (ε : ℝ) (j : ℕ) :
    e Q ε (j + 1) ≤ L Q * e Q ε j + 7 * slack Q j := by
  rw [e]
  have h₁ := root_loss (a.slack_pos j).le (a.v_error j)
  have h₂ := Real.sqrt_le_iff.mpr ⟨a.late_pos.le, a.beta_late⟩
  have h₃ := root_loss a.late_pos.le (a.info j)
  linarith only [mul_le_mul a.L_le h₁ (Real.sqrt_nonneg _) (by norm_num),
    h₂, h₃, a.late_slack j, a.slack_pos j]

end Large
end Chowla.Sample.Schedule
