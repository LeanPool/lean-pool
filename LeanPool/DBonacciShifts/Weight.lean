/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Phase

/-!
# Shifts one below a positional weight

A gap between a weight and the preceding cut puts the shift in the range of
the strict lower bound on positive canonical inputs.
-/

@[expose] public section

namespace Multinacci.CanonicalPoint

/-- The second block of the image of 0 starts with the preceding zero block.
Thus the gap between the next weight and the cut is at least its initial value. -/
theorem weight_gap (d k : ℕ) (hd : 2 ≤ d) :
    cut d k + 2 ≤ weight d (k + 1) := by
  have step (i : ℕ) :
      weight d (i + 1) = weight d i + (block d i 1).length := by
    simp [weight, block, subst, show 1 < d from hd]
  induction k with
  | zero => rw [step]; exact Nat.le_refl 2
  | succ k ih =>
    have lower : weight d k ≤ (block d (k + 1) 1).length := by
      rw [block, subst]
      split <;> simp [weight]
    rw [cut, step (k + 1)]
    omega

/-- At shift U_m - 1 the strict cut bound applies with index m - 1. -/
theorem weight_bound (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (n : ℕ) (a : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe a (true :: v) = shiftedBy d (weight d m - 1) (true :: v)) :
    d + (d - 1) * m ≤ n := by
  cases m with
  | zero => omega
  | succ k =>
    have gap := weight_gap d k hd
    exact full_bound d (weight d (k + 1) - 1) k hd (by omega) n a ok

/-- Positive Tribonacci numerals suffice, including the case m = 1. -/
theorem tribonacci_weight_bound (m : ℕ) (hm : 1 ≤ m)
    (n : ℕ) (a : Machine n)
    (ok : ∀ v, legal 3 0 (true :: v) = true →
      observe a (true :: v) = shiftedBy 3 (weight 3 m - 1) (true :: v)) :
    2 * m + 3 ≤ n := by
  rw [Nat.add_comm]
  exact weight_bound 3 m (by decide) hm n a ok

end Multinacci.CanonicalPoint
