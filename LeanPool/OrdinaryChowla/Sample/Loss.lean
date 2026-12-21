/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Rounding and single-slot losses -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem L_m : L Q ^ m Q ≤ 3 / 2 := by
  have hn := a.nq
  have h₁ : 1 / 3 ≤ log (3 / 2) := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 / 2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : log (1 + 1 / (n Q : ℝ) ^ 2) ≤ 1 / (n Q : ℝ) ^ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n Q : ℝ) ^ 2 by positivity)]
  rw [L, ← log_le_log_iff (by positivity) (by norm_num), log_pow, log_pow, Nat.cast_succ]
  apply le_trans _ h₁
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hk : (1 : ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  have hmk : (m Q : ℝ) * (k Q : ℝ) = n Q := by rw [n, Nat.cast_mul]
  have h₃ : (m Q : ℝ) * ((k Q : ℝ) + 1) ≤ 2 * (n Q : ℝ) := by
    linarith only [hmk, mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (m Q))]
  apply le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  field_simp
  linarith only [a.nlo, a.hu]

theorem L_le : L Q ≤ 3 / 2 :=
  (le_self_pow₀ (L_ge_one Q) (show m Q ≠ 0 from Nat.ne_of_gt a.m_pos)).trans a.L_m

theorem late_pos : 0 < late Q := one_div_pos.mpr (mul_pos a.uq a.wq)
theorem late_early : late Q ≤ early Q := by
  have hw := a.wq
  have hwu : log (u Q) ≤ u Q := by linarith only [a.small₁, hw]
  exact one_div_le_one_div_of_le (by positivity : 0 < log (u Q) ^ 2)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hwu hw.le)
theorem late_slack (j : ℕ) : late Q ≤ slack Q j := by
  unfold slack
  split
  · exact a.late_early
  · exact le_rfl
theorem slack_pos (j : ℕ) : 0 < slack Q j := a.late_pos.trans_le (a.late_slack j)

end Large

end Chowla.Sample.Schedule
