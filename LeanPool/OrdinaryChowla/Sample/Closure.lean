/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The public period and the dictionary budget -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

/-- The new period is charged to half the available dictionary budget. -/
theorem public_cost {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    {j : ℕ} (hj : j < m Q) {H : ℕ} (hH : Q ^ (2 ^ j) ≤ H) :
    20 * n Q * B Q B₀ (j + 1) ≤ (H : ℝ) * rho Q (j + 1) := by
  have hq : 0 < (Q : ℝ) := by linarith only [a.q1]
  have H₁ : (Q : ℝ) ^ (2 ^ j) ≤ (H : ℝ) := by exact_mod_cast hH
  have H₂ : 0 < (H : ℝ) := lt_of_lt_of_le (by positivity) H₁
  have hb1 := B_pos Q (by linarith only [hb] : 0 < B₀) (j + 1)
  have hn := a.nq
  have hl := log_le_log (by positivity) H₁
  rw [log_pow, Nat.cast_pow, Nat.cast_ofNat] at hl
  rw [← log_le_log_iff (by positivity) (mul_pos H₂ (rho_pos ..)),
    log_mul H₂.ne' (rho_pos ..).ne', rho, log_exp]
  have h₁ := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)) a.logQ.le
  linarith only [a.log_public hb hb' (Nat.succ_le_of_lt hj), hl, h₁, a.g_hi j]

theorem retained_cost (j : ℕ) : 2 * (R Q j) ^ 2 * theta Q j * rho Q j ≤ rho Q (j + 1) := by
  have hr := R_pos Q j
  have ht := theta_pos Q j
  have hp := rho_pos Q j
  rw [← log_le_log_iff (by positivity) (rho_pos ..),
    log_mul (by positivity) hp.ne', log_mul (by positivity) ht.ne',
    log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat,
    theta, rho, rho, log_exp, log_exp, log_exp, g_succ]
  linarith only [a.hu, a.ug j, a.log_R j, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem closure {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    {j : ℕ} (hj : j < m Q) {D H N M : ℕ} (hN : N = D * H) (hH : Q ^ (2 ^ j) ≤ H)
    (hp : log (2 * (M : ℝ)) ≤ 10 * n Q * D) :
    log (2 * (M : ℝ)) + theta Q j * D * ((H : ℝ) * rho Q j / B Q B₀ j) ≤
      N * rho Q (j + 1) / B Q B₀ (j + 1) := by
  have hb0 : 0 < B₀ := by linarith only [hb]
  have hb1 := B_pos Q hb0 j
  have hb2 := B_pos Q hb0 (j + 1)
  have hr := R_pos Q j
  have h₁ : 2 * log (2 * (M : ℝ)) * B Q B₀ (j + 1) ≤ (N : ℝ) * rho Q (j + 1) := by
    rw [hN, Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hp hb2.le,
      mul_le_mul_of_nonneg_left (a.public_cost hb hb' hj hH) (Nat.cast_nonneg (α := ℝ) D)]
  have h₂ : 2 * (theta Q j * D * ((H : ℝ) * rho Q j / B Q B₀ j)) * B Q B₀ (j + 1) ≤
      (N : ℝ) * rho Q (j + 1) := by
    rw [B_succ, hN, Nat.cast_mul]
    calc
      _ = ((D : ℝ) * H) * (2 * (R Q j) ^ 2 * theta Q j * rho Q j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (a.retained_cost j) (by positivity)
  rw [le_div_iff₀ hb2]
  linarith only [h₁, h₂]

end Large
end Chowla.Sample.Schedule
