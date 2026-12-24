/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF

/-!
# Width budget for postorder placement (§5)

A vertex with b children increases the running maximum plus two by
a factor at most (b+1)^2. Charge this factor to its b/t groups, using
b=t*d with d ≥ t-1. All estimates are in base two and use integers.
-/

@[expose] public section

namespace SlotTree.Width

variable {b t q z W M m k : ℕ}

theorem update (bound : W ≤ b * (M + 2)) :
    b * (M + W + 1 + 1) - 1 + 2 ≤ (b + 1) ^ 2 * (M + 2) := by
  have h := Nat.mul_le_mul_left b bound
  have one : b * (M + W + 1 + 1) ≤ b * (b + 1) * (M + 2) := by
    nlinarith only [h]
  have two : b * (b + 1) * (M + 2) + 2 ≤ (b + 1) ^ 2 * (M + 2) := by
    nlinarith only [Nat.zero_le (b * M), Nat.zero_le b, Nat.zero_le M]
  omega

theorem charge (ht : 0 < t) (mult : t ∣ b) (room : t * (z + q) ≤ b) (large : t ≤ q + 1) :
    (b + 1) ^ 2 ≤ 2 ^ (4 * (b / t)) := by
  obtain ⟨d, rfl⟩ := mult
  rw [Nat.mul_div_cancel_left _ ht]
  have le : z + q ≤ d := Nat.le_of_mul_le_mul_left room ht
  have h : t * d + 1 ≤ (d + 1) ^ 2 := by
    nlinarith only [Nat.mul_le_mul_right d (show t ≤ d + 1 by omega), Nat.zero_le d]
  calc
    _ ≤ ((d + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h _
    _ ≤ (((2 : ℕ) ^ d) ^ 2) ^ 2 := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (show d + 1 ≤ 2 ^ d from Nat.lt_two_pow_self) _) _
    _ = _ := by rw [← pow_mul, ← pow_mul, show d * (2 * 2) = 4 * d by ring]

theorem vertex (pos : 0 < b) (mult : t ∣ b) (room : t * (z + q) ≤ b)
    (bound : W ≤ b * (M + 2)) (large : t ≤ q + 1)
    (children : M + 2 ≤ 2 ^ (4 * (k / t) * b) * (m + 2)) :
    b * (M + W + 1 + 1) - 1 + 2 ≤ 2 ^ (4 * (b * (k + 1) / t)) * (m + 2) := by
  have ht := Nat.pos_of_dvd_of_pos mult pos
  have counts : b / t + k / t * b ≤ b * (k + 1) / t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [add_mul, mul_right_comm (k / t), mul_add, mul_one, mul_comm b k, add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self k t))
      (Nat.div_mul_le_self b t)
  calc
    _ ≤ _ := update bound
    _ ≤ 2 ^ (4 * (b / t)) * (2 ^ (4 * (k / t) * b) * (m + 2)) :=
      Nat.mul_le_mul (charge ht mult room large) children
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add, mul_assoc 4 (k / t) b, ← mul_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ counts))

end SlotTree.Width
