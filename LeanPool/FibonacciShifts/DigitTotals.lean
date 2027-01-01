/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.DigitMass

/-!
# Summing tail counts for the excess

The full and partial last blocks have different correction terms.
-/

@[expose] public section

namespace FibShift.Distribution
open Nat Finset

lemma digit_tail_sum (r : ℕ) :
    (∑ i ∈ range r, fib (r + 3 - i)) + 5 = fib (r + 5) := by
  induction r with
  | zero => rw [sum_range_zero]; decide
  | succ r ih =>
    rw [sum_range_succ']
    simp only [show ∀ i, r.succ + 3 - (i + 1) = r + 3 - i from fun i => by omega, Nat.sub_zero]
    have u : fib (r + 6) = fib (r + 4) + fib (r + 5) := fib_add_two
    change (∑ i ∈ range r, fib (r + 3 - i)) + fib (r + 4) + 5 = fib (r + 6)
    omega

/-- Combine the tails in a partial final block. The input c j counts
shifts in the entire sample with excess at least j. -/
theorem digit_count_mass (K : ℕ) (hk : 2 ≤ K) (c : ℕ → ℕ) (z : Word)
    (n : z.length = K - 2)
    (hc : ∀ j, 2 ≤ j → j ≤ K → c j + 3 + value (z.drop (j - 2)) = fib (K - j + 4)) :
    (∑ i ∈ range (K - 2), c (3 + i)) + 3 * (K - 2) + raise z + 5 =
      fib (K + 3) + 2 * (z.filter id).length := by
  have point (i : ℕ) (a : i ∈ range (K - 2)) :
      c (3 + i) + 3 + value (z.drop (i + 1)) = fib (K - 2 + 3 - i) := by
    have hi := mem_range.mp a
    have u := hc (3 + i) (by omega) (by omega)
    rwa [show 3 + i - 2 = i + 1 by omega, show K - (3 + i) + 4 = K - 2 + 3 - i by omega] at u
  have h := sum_congr (rfl : range (K - 2) = range (K - 2)) point
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl), card_range] at h
  have d := digit_mass z
  rw [n] at d
  have e := digit_tail_sum (K - 2)
  rw [show K - 2 + 5 = K + 3 by omega] at e
  omega

theorem complete_count_mass (K : ℕ) (hk : 2 ≤ K) (c : ℕ → ℕ)
    (hc : ∀ j, 2 ≤ j → j ≤ K → c j + 2 = fib (K - j + 4)) :
    (∑ i ∈ range (K - 2), c (3 + i)) + 2 * K + 1 = fib (K + 3) := by
  have point (i : ℕ) (a : i ∈ range (K - 2)) :
      c (3 + i) + 2 = fib (K - 2 + 3 - i) := by
    have hi := mem_range.mp a
    have u := hc (3 + i) (by omega) (by omega)
    rwa [show K - (3 + i) + 4 = K - 2 + 3 - i by omega] at u
  have h := sum_congr (rfl : range (K - 2) = range (K - 2)) point
  rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), card_range] at h
  have e := digit_tail_sum (K - 2)
  rw [show K - 2 + 5 = K + 3 by omega] at e
  omega

end FibShift.Distribution
