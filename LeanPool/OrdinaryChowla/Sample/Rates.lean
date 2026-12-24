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

/-! # Geometric decay and per-stage losses -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem cmp_one (j : ℕ) : 1 ≤ cmp Q j := by
  have hu := a.uq
  unfold cmp
  split <;> exact Real.one_le_exp (by positivity)

theorem R_one (j : ℕ) : 1 ≤ R Q j := one_le_pow₀ (a.cmp_one j)

theorem B_one {B₀ : ℝ} (hb : 1 ≤ B₀) (j : ℕ) : 1 ≤ B Q B₀ j := by
  induction j with
  | zero => exact hb
  | succ j ih => exact one_le_mul_of_one_le_of_one_le ih (one_le_pow₀ (a.R_one j))

theorem g_mono : Monotone (g Q) := by
  have hu := a.uq
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 13 / 10) hij) (by positivity)

theorem g_lo (j : ℕ) : u Q * √(u Q) ≤ g Q j := by
  apply le_trans _ (a.g_mono (Nat.zero_le j))
  rw [g, pow_zero, mul_one, Real.sqrt_eq_rpow]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le a.u1
    (show (1 : ℝ) + 1 / 2 ≤ 19 / 10 by norm_num))
  rw [Real.rpow_add a.uq, Real.rpow_one]

theorem ug (j : ℕ) : u Q ≤ g Q j := by
  have h : 1 ≤ √(u Q) := by simpa using Real.sqrt_le_sqrt a.u1
  exact (le_mul_of_one_le_right a.uq.le h).trans (a.g_lo j)

theorem g_hi (j : ℕ) : g Q (j + 1) ≤ (2 : ℝ) ^ j * log Q / 2 := by
  have h₁ : u Q ^ (19 / 10 : ℝ) ≤ u Q ^ 2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le a.u1 (show (19 / 10 : ℝ) ≤ 2 by norm_num))
  have h₂ : u Q ^ (19 / 10 : ℝ) * (13 / 10) ≤ log Q / 2 := by
    linarith only [h₁, a.tiny_log (show 2 ≤ 20 by decide), sq_nonneg (u Q)]
  have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 10)
    (by norm_num : (13 / 10 : ℝ) ≤ 2) j
  rw [g, pow_succ]
  have hu := a.uq
  linarith only [mul_le_mul h₃ h₂ (by positivity) (by positivity)]

theorem g_exp (j : ℕ) : exp ((j : ℝ) / 5) ≤ g Q j := by
  have h₁ : (1 : ℝ) / 5 ≤ log (13 / 10) := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (13 / 10 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : 1 ≤ (u Q) ^ (19 / 10 : ℝ) := Real.one_le_rpow a.u1 (by norm_num)
  apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ (13 / 10 : ℝ) ^ j) h₂)
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) j)]

theorem g_h : u Q ^ 20 ≤ g Q (h Q) := by
  have hu := a.uq
  apply le_trans _ (a.g_exp _)
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow, Nat.cast_ofNat]
  linarith only [hlo Q]

theorem g_m : exp (20 * u Q) ≤ g Q (m Q) :=
  (exp_le_exp.mpr (by linarith only [mlo Q] : 20 * u Q ≤ (m Q : ℝ) / 5)).trans (a.g_exp _)

theorem n8 : (n Q : ℝ) ^ 8 ≤ u Q ^ 16 := by
  rw [show (16 : ℕ) = 2 * 8 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) a.nhi _

theorem sqrt_cost : 100 * (k Q : ℝ) ≤ √(u Q) := by
  apply Real.le_sqrt (by positivity) a.uq.le |>.mpr
  have hh := pow_le_pow_left₀ (by positivity) a.khi 2
  linarith only [hh, a.small_pow (show 2 ≤ 12 by decide), sq_nonneg (log (u Q))]

theorem log_cmp (j : ℕ) : log (cmp Q j) ≤ 100 * (n Q : ℝ) ^ 7 := by
  unfold cmp
  split <;> rw [log_exp]
  · linarith only [a.nlo, a.hu, le_self_pow₀ a.n1 (show (7 : ℕ) ≠ 0 by decide)]

theorem log_R (j : ℕ) : log (R Q j) ≤ g Q j / 20 := by
  rw [R, log_pow]
  by_cases hj : j < h Q
  · rw [cmp, ite_eq_left hj, log_exp]
    linarith only [a.g_lo j, mul_le_mul_of_nonneg_left a.sqrt_cost a.uq.le]
  · have h₁ : 2000 ≤ u Q ^ 4 := by
      linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
    have h₂ : 2000 * u Q ^ 16 ≤ u Q ^ 20 := by
      rw [show (20 : ℕ) = 4 + 16 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    have h₃ : log (cmp Q j) ≤ 100 * (n Q : ℝ) ^ 7 := a.log_cmp _
    have h₄ := mul_le_mul a.k_le h₃ (log_nonneg (a.cmp_one _)) a.nq.le
    linarith only [h₄, a.n8, h₂, a.g_h, a.g_mono (le_of_not_gt hj)]

theorem log_B_stage {B₀ : ℝ} (hb : 1 ≤ B₀) (j : ℕ) : log (B Q B₀ j) ≤
    log B₀ + 200 * ((j : ℝ) * k Q) * (n Q : ℝ) ^ 7 := by
  induction j with
  | zero => simp only [B_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, le_refl]
  | succ j ih =>
    rw [B_succ, log_mul (B_pos Q (by linarith only [hb] : 0 < B₀) _).ne'
      (pow_pos (R_pos ..) _).ne', log_pow, Nat.cast_ofNat, R, log_pow, Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (a.log_cmp j) (Nat.cast_nonneg (α := ℝ) (k Q))]

theorem log_B {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {j : ℕ} (hj : j ≤ m Q) :
    log (B Q B₀ j) ≤ 2 * exp (u Q / 4) := by
  have h₁ : log B₀ ≤ exp (u Q / 4) := by
    have ht := Real.log_le_log (by linarith only [hb] : 0 < B₀) hb'
    rwa [cap₀, log_exp] at ht
  have h₂ : (j : ℝ) * k Q ≤ n Q := by exact_mod_cast (Nat.mul_le_mul_right (k Q) hj)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (n Q : ℝ) ^ 7 by positivity)
  linarith only [a.log_B_stage hb j, h₁, h₃, a.n8, a.tiny_pow (show 16 ≤ 20 by decide),
    exp_pos (u Q / 4)]

theorem log_public {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {j : ℕ} (hj : j ≤ m Q) :
    log (20 * n Q * B Q B₀ j) ≤ log Q / 2 := by
  have hn := a.nq
  have hu : 8 * exp (u Q / 4) ≤ log Q := by
    have hw : 8 ≤ exp (3 * u Q / 4) := by
      linarith only [a.hu, add_one_le_exp (3 * u Q / 4)]
    apply (mul_le_mul_of_nonneg_right hw (exp_pos (u Q / 4)).le).trans
    rw [← exp_add, show 3 * u Q / 4 + u Q / 4 = u Q by ring, a.exp_u]
  have hb0 : 0 < B₀ := by linarith only [hb]
  rw [log_mul (by positivity) (B_pos _ hb0 _).ne', log_mul (by norm_num) hn.ne']
  have ht := a.tiny_pow (show 1 ≤ 20 by decide)
  rw [pow_one] at ht
  linarith only [a.log_B hb hb' hj, a.log_n, ht, a.small₁, a.hw, hu,
    Real.log_le_sub_one_of_pos (show 0 < (20 : ℝ) by norm_num)]

end Large
end Chowla.Sample.Schedule
