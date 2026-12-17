/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Derangements
import Mathlib.Tactic.Ring

/-! # Integer weights in the cycle coefficient bound

The recurrence uses two consecutive rows, indexed by the number of
nontrivial cycles. The scaling identity is given without subtraction in
the exponent, so it includes the impossible indices.
-/

public section

namespace LiebAll.Cycles

/-- Given rows for `n` and `n+1` letters, produce the row for `n+2`. -/
@[expose] def nextRow (n : ℕ) (earlier prev : List ℕ) : List ℕ :=
  0 :: List.ofFn (fun i : Fin (n/2 + 1) =>
    (n+1) * (8 * prev[i.val+1]?.getD 0 + (i.val+1)^2 * earlier[i.val]?.getD 0))

/-- The scaled counts for `n` and `n+1` letters. -/
@[expose] def rows : ℕ → List ℕ × List ℕ
  | 0 => ([1], [0])
  | n+1 =>
    let p := rows n
    (p.2, nextRow n p.1 p.2)

/-- The integer cycle coefficient from the recurrence, with zero outside the computed row. -/
@[expose] def weight (n k : ℕ) : ℕ := (rows n).1[k]?.getD 0

theorem weight_zero (k : ℕ) : weight 0 k = if k = 0 then 1 else 0 := by
  cases k <;> rfl

theorem weight_one (k : ℕ) : weight 1 k = 0 := by
  cases k <;> rfl

theorem weight_succ_zero (n : ℕ) : weight (n+1) 0 = 0 := by
  cases n <;> rfl

theorem weight_succ (n k : ℕ) (hk : 2 * k ≤ n) :
    weight (n+2) (k+1) =
      (n+1) * (8 * weight (n+1) (k+1) + (k+1)^2 * weight n k) := by
  change (nextRow n (rows n).1 (rows n).2)[k+1]?.getD 0 = _
  rw [nextRow, List.getElem?_cons_succ, List.getElem?_ofFn, dite_eq_left (by omega)]
  rfl

theorem weight_impossible {n k : ℕ} (hn : n < 2 * k) : weight n k = 0 := by
  match n, k with
  | 0, k => rw [weight_zero, ite_eq_right (by omega)]
  | 1, k => exact weight_one k
  | _+2, 0 => omega
  | n+2, k+1 =>
    change (nextRow n (rows n).1 (rows n).2)[k+1]?.getD 0 = _
    rw [nextRow, List.getElem?_cons_succ, List.getElem?_ofFn, dite_eq_right (by omega)]
    rfl

theorem weight_spec (n k : ℕ) :
    weight n k * 8^(2*k) = 8^n * k.factorial^2 * derangementCount n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k with
    | zero => rw [derangementCount_zero_zero]; rfl
    | succ k =>
      rw [derangementCount_zero (by omega), weight_impossible (by omega), zero_mul, mul_zero]
  | one =>
    rw [weight_one, zero_mul]
    cases k with
    | zero => rw [derangementCount_succ_zero, mul_zero]
    | succ k => rw [derangementCount_zero (by omega), mul_zero]
  | more n ih₀ ih₁ =>
    cases k with
    | zero => rw [weight_succ_zero, derangementCount_succ_zero, zero_mul, mul_zero]
    | succ k =>
      by_cases hk : 2*k ≤ n
      · rw [weight_succ n k hk, derangementCount_succ, Nat.factorial_succ]
        calc
          _ = (n+1) * (8 * (weight (n+1) (k+1) * 8^(2*(k+1))) +
              (k+1)^2 * 8^2 * (weight n k * 8^(2*k))) := by ring
          _ = _ := by rw [ih₀, ih₁, Nat.factorial_succ k]; ring
      · rw [derangementCount_zero (by omega), weight_impossible (by omega), zero_mul, mul_zero]

end LiebAll.Cycles
