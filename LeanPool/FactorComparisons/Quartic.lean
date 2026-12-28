/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Double
public import LeanPool.FactorComparisons.Upper
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A quartic lower bound from the two orientations

A family of periodic words with a fourth-power lower bound.
-/

@[expose] public section

namespace FactorBound.PowerTests

private def squares (s : ℕ) := ∑ i : Fin s, (s-i.val)^2

private def weights (s : ℕ) := ∑ i : Fin s, i.val*(s-i.val)^2

private lemma squares_step (s : ℕ) :
    squares (s + 1) = (s + 1) ^ 2 + squares s := by
  unfold squares
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]

private lemma weights_step (s : ℕ) :
    weights (s + 1) = weights s + squares s := by
  unfold weights squares
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
    zero_mul, zero_add, add_mul, one_mul, Finset.sum_add_distrib]

private lemma squares_identity (s : ℕ) :
    6 * squares s = s * (s + 1) * (2 * s + 1) := by
  induction s with
  | zero => simp [squares]
  | succ s ih =>
    rw [squares_step, mul_add, ih]
    ring

private lemma weights_identity (s : ℕ) :
    12 * weights (s + 1) = (s + 2) * (s + 1) ^ 2 * s := by
  induction s with
  | zero => simp [weights]
  | succ s ih =>
    rw [weights_step (s+1), mul_add, ih,
      show 12*squares (s+1) = 2*(6*squares (s+1)) by ring, squares_identity]
    ring

private lemma count_identity (s : ℕ) :
    12 * (∑ u : Fin s, (u.val - 1) * (s - u.val) ^ 2) = s * (s - 1) ^ 2 * (s - 2) := by
  cases s with
  | zero => simp
  | succ s =>
    have split : (∑ u : Fin (s+1), (u.val-1)*(s+1-u.val)^2) = weights s := by
      rw [Fin.sum_univ_succ]
      simp [weights]
    rw [split]
    cases s with
    | zero => simp [weights]
    | succ s =>
      rw [weights_identity]
      simp

/-- The quartic bound also covers the small exponents, where the
contribution of this family is zero. -/
theorem quartic (k s : ℕ) (hk : 2 ≤ k)
    (r : ℕ) (q : Fin r) (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (correct : ∀ w, accepts q f out w ↔ equalAt (mark (k ^ s)) (w.foldl extend initial)) :
    s * (s - 1) ^ 2 * (s - 2) ≤ 6 * r := by
  rw [←count_identity]
  have bound := Nat.mul_le_mul_left 6 (two_sided k s hk r q f out correct)
  omega

end FactorBound.PowerTests
