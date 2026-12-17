/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Data.Nat.Log

/-! # Native width and packed address cost

A fixed multiple of the exact native binary width still gives a polynomial
bound in the original physical depth for packed-address and rival counts.
-/

@[expose] public section

namespace C200.CloudOriginalWidth

/-- An arbitrary fixed exponent on the native word width is polynomial in the original depth. -/
theorem packed_address_count_le (A K M d w : ℕ)
    (hw : w ≤ K * (((d + 1).log2 + 1) * M)) :
    2 ^ (A * w) ≤ (2 * (d + 1)) ^ (A * K * M) := by
  have hwidth : 2 ^ ((d + 1).log2 + 1) ≤ 2 * (d + 1) := by
    rw [Nat.log2_eq_log_two, Nat.pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero d))
  calc
    2 ^ (A * w) ≤ 2 ^ (A * (K * (((d + 1).log2 + 1) * M))) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A hw)
    _ = (2 ^ ((d + 1).log2 + 1)) ^ (A * K * M) := by
      rw [← Nat.pow_mul]
      congr 1
      ac_rfl
    _ ≤ (2 * (d + 1)) ^ (A * K * M) :=
      Nat.pow_le_pow_left hwidth _

end C200.CloudOriginalWidth
