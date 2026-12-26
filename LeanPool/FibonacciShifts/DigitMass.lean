/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Distribution

/-!
# Sums of truncated Fibonacci numerals

The deleted digits contribute a correction involving the number of ones in the word.
-/

@[expose] public section

namespace FibShift.Distribution
open Nat Finset

/-- Sum of all values obtained by deleting a positive number of low digits.
The correction counts the ones in the original word. No legality is needed. -/
theorem digit_mass (w : Word) :
    (∑ i ∈ range w.length, value (w.drop (i + 1))) +
      2 * (w.filter id).length = raise w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, sum_range_succ', rc]
    cases b <;> simp [digit] <;> omega

/-- A legal word has room for one extra one only at its low endpoint. -/
theorem ones_endpoint (w : Word) (h : OK w) :
    2 * (w.filter id).length ≤ w.length + digit (last w) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    have a := ih h.1
    cases b
    · have u : digit (last w) ≤ 1 := by cases last w <;> decide
      simp [last, digit]
      omega
    · rw [h.2 rfl] at a
      simp [last, digit] at a ⊢
      omega

theorem ones_bound (w : Word) (h : OK w) :
    2 * (w.filter id).length ≤ w.length + 1 := by
  have a := ones_endpoint w h
  have b : digit (last w) ≤ 1 := by cases last w <;> decide
  omega

end FibShift.Distribution
