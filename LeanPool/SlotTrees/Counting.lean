/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Tree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity.Finset

/-!
# Counting the slots and inverting the size bound

At depth d, b < B^(d+1). The bound on (slots + 1) multiplies the
successive bounds on (b + 1); this keeps the triangular exponent.
We invert by budgeting h+1 ≤ 2F(n) and B² ≤ log n.
-/

@[expose] public section

namespace SlotTree
open Real
noncomputable section

/-- The sum of the successive depth exponents in the slot-count bound. -/
def exponent : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, d => (d + 1) + exponent n (d + 1)

theorem twice_exponent (n d : ℕ) :
    2 * exponent n d = n * (2 * d + n + 1) := by
  induction n generalizing d with
  | zero => simp [exponent]
  | succ n ih =>
    rw [exponent, Nat.mul_add, ih]
    ring

theorem slot_bound {b B : ℕ} (hB : 0 < B) (h d : ℕ) (hb : b < B ^ (d + 1)) :
    slots B h b + 1 ≤ B ^ (exponent h d) := by
  induction h generalizing b d with
  | zero => simp [slots, exponent]
  | succ h ih =>
    have step : b * B < B ^ (d + 1 + 1) := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_right hb hB
    rw [slots, exponent, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (show b + 1 ≤ B ^ (d + 1) from hb) (ih _ step))
    rw [Nat.succ_mul]
    omega

/-- The scale of the additive gap, √(log n / log log n). -/
def F (n : ℕ) := √(log n / log (log n))

theorem size_budget_factor {n h B b c : ℕ} (logN : 0 < log n) (loglog : 0 < log (log n))
    (hB : c ≤ B) (hb : b < B) (base : (B : ℝ) ^ 2 ≤ log n)
    (height : (h : ℝ) + 2 ≤ 2 * F n) :
    c * (slots B h b + 1) ≤ n := by
  have hn : (0 : ℝ) < n := by
    by_contra! h'
    have h0 : (n : ℝ) = 0 := le_antisymm h' (Nat.cast_nonneg _)
    simp [h0] at logN
  let e := exponent h 0
  have hpos : 0 < B := by omega
  have cost : c * (slots B h b + 1) ≤ B ^ (e + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (slot_bound hpos h 0 (by simpa using hb)) hB
  apply cost.trans
  have pb : (0 : ℝ) < B := by exact_mod_cast hpos
  have c := Real.log_le_log (by positivity) base
  rw [Real.log_pow] at c
  push_cast at c
  have he : 2 * (e : ℝ) = (h : ℝ) * (h + 1) := by
    have := twice_exponent h 0
    simp only [Nat.mul_zero, zero_add] at this
    exact_mod_cast this
  have ht : 2 * ((e : ℝ) + 1) ≤ (2 * F n) ^ 2 := by
    nlinarith only [he, sq_le_sq₀ (by positivity : 0 ≤ (h : ℝ) + 2)
      (by linarith : 0 ≤ 2 * F n) |>.mpr height, Nat.cast_nonneg (α := ℝ) h]
  have hf : F n ^ 2 * log (log n) = log n := by
    rw [F, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ loglog.ne']
  suffices hh : (B : ℝ) ^ (e + 1) ≤ n by exact_mod_cast hh
  apply (Real.log_le_log_iff (by positivity) hn).mp
  rw [Real.log_pow]
  push_cast
  nlinarith only [hf, mul_le_mul_of_nonneg_right ht loglog.le,
    mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (e : ℝ) + 1)]

theorem size_budget {n h B b : ℕ} (logN : 0 < log n) (loglog : 0 < log (log n))
    (hB : 6 ≤ B) (hb : b < B) (base : (B : ℝ) ^ 2 ≤ log n)
    (height : (h : ℝ) + 2 ≤ 2 * F n) :
    6 * (slots B h b + 1) ≤ n :=
  size_budget_factor logN loglog hB hb base height

end
end SlotTree
