/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFifteenDetect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Three finite pigeonhole inequalities for short column relations. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

variable {N f n : ℕ}

private theorem enough (big : 32768 ≤ N) (h : N ≤ 2 * f ^ 2) : 128 ≤ f := by
  by_contra! w
  have e := Nat.mul_self_le_mul_self (show f ≤ 127 by omega)
  rw [sq] at h
  omega

private theorem twice (n : ℕ) : n.choose 2 * 2 + n = n ^ 2 := by
  have e := Nat.choose_succ_right_eq n 1
  rw [show 1 + 1 = (2 : ℕ) by decide, Nat.choose_one_right, Nat.mul_sub_left_distrib, mul_one] at e
  have h : n ≤ n * n := by simpa only [sq] using (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  rw [sq]
  omega

theorem triples_room (big : 32768 ≤ N) (h : N ≤ 2 * f ^ 2) : N < f.choose 3 := by
  have w := enough big h
  have tr := Nat.choose_succ_right_eq f 2
  rw [show 2 + 1 = (3 : ℕ) by decide] at tr
  have p : 2 * f ≤ f ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right f (by omega)
  have u := Nat.mul_le_mul_left (f.choose 2) (show 30 ≤ f - 2 by omega)
  have v := twice f
  have : 0 < f ^ 2 := by positivity
  omega

theorem short_room (big : 32768 ≤ N) (h : 2 * N ≤ f ^ 2) : N < f + f.choose 2 := by
  have w := enough big (f := f) (by omega)
  have v := twice f
  omega

theorem shifted_room (big : 32768 ≤ N) (h : 2 * N ≤ f ^ 2) (few : f ≤ n + 4) :
    N < n.choose 2 * 2 := by
  have w := enough big (f := f) (by omega)
  have v := twice n
  have u : 40 * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
  nlinarith only [v, u, Nat.mul_self_le_mul_self few, h, show 124 ≤ n by omega]

end
end ThreeWeight.General.IntegralWalsh.Fifteen
