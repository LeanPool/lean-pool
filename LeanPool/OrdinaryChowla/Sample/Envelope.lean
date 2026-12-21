/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform slot bounds, early and late -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem early_E {i : ℕ} (hi : i ≤ h Q * k Q) : E Q i ≤ 2 * u Q := by
  have hw := a.wq
  have hb : (i : ℝ) ≤ 101 * log (u Q) * (6 * log (u Q)) := by
    apply le_trans (b := (h Q : ℝ) * k Q) (by exact_mod_cast hi)
    exact mul_le_mul a.hhi a.khi (by positivity) (by positivity)
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * log (u Q) ^ 10)
    (fun t ht => by rw [v, ite_eq_left (lt_of_lt_of_le (mem_range.mp ht) hi)])
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  unfold E
  linarith only [hs, a.small, a.hu]

theorem late_E {i : ℕ} (hi : i ≤ n Q) : E Q i ≤ 50 * (n Q : ℝ) ^ 7 := by
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * (n Q : ℝ) ^ 6)
    (fun t _ => mul_le_mul_of_nonneg_left (a.v_hi t) (by norm_num))
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (by positivity))
  unfold E
  linarith only [hs, a.nlo, a.hu, le_self_pow₀ a.n1 (show (7 : ℕ) ≠ 0 by decide)]

theorem log_n : log (n Q) ≤ 2 * log (u Q) := by
  have ht := Real.log_le_log a.nq a.nhi
  rwa [Real.log_pow, Nat.cast_ofNat] at ht

theorem log_width : log (256 * (n Q : ℝ) ^ 2) ≤ u Q := by
  have ht : log 256 ≤ 8 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hn := a.nq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  linarith only [ht, a.log_n, a.small₁, a.hw]

theorem cap {j : ℕ} (hj : j < m Q) :
    256 * (n Q : ℝ) ^ 2 * log (X Q ((j + 1) * k Q)) ≤ cmp Q j := by
  rw [log_X]
  have hn := a.nq
  rw [← Real.log_le_log_iff (by positivity) (cmp_pos ..),
    Real.log_mul (by positivity) (exp_pos _).ne', log_exp, cmp]
  split
  · next h₁ =>
      rw [log_exp]
      linarith only [a.early_E (Nat.mul_le_mul_right (k Q) (Nat.succ_le_of_lt h₁)),
        a.log_width, a.hu]
  · rw [log_exp]
    have ht : (j + 1) * k Q ≤ n Q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    linarith only [a.late_E ht, a.log_width, a.nlo, a.hu,
      le_self_pow₀ a.n1 (show (7 : ℕ) ≠ 0 by decide)]

theorem X_zero : (Q : ℝ) ^ 4 ≤ X Q 0 := by
  have hq : 0 < (Q : ℝ) := by linarith only [a.q1]
  have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h4 : 4 ≤ exp 2 := by
    rw [show (2 : ℝ)=1 + 1 by norm_num, Real.exp_add]
    linarith only [pow_le_pow_left₀ (by norm_num) h2 2]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..), Real.log_pow,
    Nat.cast_ofNat, log_X, E, sum_range_zero, add_zero, Real.exp_add, a.exp_u, mul_comm]
  exact mul_le_mul_of_nonneg_left h4 a.logQ.le

theorem ranges : Ranges Q where
  hQ := a.q2
  hn := a.n2
  hk := a.k_pos
  hv := a.v_lo
  base := by
    apply le_trans _ a.X_zero
    have h2 : (2 : ℝ) ≤ Q := by exact_mod_cast a.q2
    rw [show (4 : ℕ)=2 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [sq]; gcongr) _
  large := by
    have h2 : (200 : ℝ) ≤ Q := by exact_mod_cast (show 200 ≤ Q by have := a.hQ; omega)
    exact (pow_le_pow_left₀ (by norm_num) h2 _).trans a.X_zero
  wide := by
    apply le_trans _ a.X_zero
    convert pow_le_pow_left₀ (by positivity) a.n_le 4 using 1
    ring
  next := fun i => X_next (a.v_lo i)
  cap := fun _ h => a.cap h

end Large
end Chowla.Sample.Schedule
