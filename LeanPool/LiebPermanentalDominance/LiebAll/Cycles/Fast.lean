/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Support
import Mathlib.Tactic.Linarith

/-! # Efficient integer arithmetic for support tests

Advance through the two preceding rows in parallel, avoiding repeated
indexing. An upper bound on the square root only needs a few iterations
of the arithmetic–geometric mean inequality. The last iteration alone
certifies the estimate, independently of the accuracy of the seed.
-/

public section

namespace LiebAll.Cycles

/-- The coefficient row formed by combining the two preceding rows of the weight recurrence. -/
@[expose] def zipWeights (n k : ℕ) (p q : List ℕ) : List ℕ :=
  match p with
  | [] => []
  | h :: t => (n * (8 * q.headD 0 + k*k*h)) :: zipWeights n (k+1) t q.tail

/-- Two successive rows maintained by the iterative cycle-weight recurrence. -/
@[expose] def fastRows : ℕ → List ℕ × List ℕ
  | 0 => ([1],[0])
  | n+1 =>
    let p := fastRows n
    (p.2, 0 :: zipWeights (n+1) 1 p.1 p.2.tail)

/-- The cycle coefficient obtained from the iterative recurrence, with zero outside the computed
row. -/
@[expose] def fastWeight (n k : ℕ) := (fastRows n).1[k]?.getD 0

private theorem zipWeights_length (n k : ℕ) (p q : List ℕ) :
    (zipWeights n k p q).length = p.length := by
  induction p generalizing k q with
  | nil => rfl
  | cons h t ih => rw [zipWeights, List.length_cons, ih, List.length_cons]

private theorem zipWeights_get (n k i : ℕ) (p q : List ℕ) (hi : i < p.length) :
    (zipWeights n k p q)[i]?.getD 0 =
      n * (8 * q[i]?.getD 0 + (k+i)^2 * p[i]?.getD 0) := by
  induction i generalizing k p q with
  | zero =>
    cases p with
    | nil => simp only [List.length_nil, Nat.not_lt_zero] at hi
    | cons h t =>
      rw [zipWeights, List.getElem?_cons_zero, List.getElem?_cons_zero, pow_two, add_zero]
      cases q <;> rfl
  | succ i ih =>
    cases p with
    | nil => simp only [List.length_nil, Nat.not_lt_zero] at hi
    | cons h t =>
      rw [List.length_cons, Nat.succ_lt_succ_iff] at hi
      rw [zipWeights, List.getElem?_cons_succ, ih _ _ _ hi, List.getElem?_tail,
        List.getElem?_cons_succ, show k+1+i = k+(i+1) by omega]

private theorem fastRows_length (n : ℕ) : (fastRows n).1.length = n/2+1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    change (0 :: zipWeights (n+1) 1 (fastRows n).1 (fastRows n).2.tail).length = _
    rw [List.length_cons, zipWeights_length, ih]
    omega

theorem fastWeight_eq (n k : ℕ) : fastWeight n k = weight n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    by_cases hk : n+2 < 2*k
    · rw [weight_impossible hk, fastWeight, List.getElem?_eq_none (by rw [fastRows_length]; omega)]
      rfl
    cases k with
    | zero => rfl
    | succ k =>
      rw [weight_succ _ _ (by omega), ← ih₀, ← ih₁]
      change (0 :: zipWeights (n+1) 1 (fastRows n).1 (fastRows n).2.tail)[k+1]?.getD 0 = _
      rw [List.getElem?_cons_succ, zipWeights_get _ _ _ _ _ (by rw [fastRows_length]; omega),
        List.getElem?_tail, add_comm 1 k]
      rfl

/-- A rounded arithmetic mean of `x` and a strict upper bound for the
quotient by `x`. -/
@[expose] def rootStep (a x : ℕ) : ℕ := (a / x + x + 2) / 2

theorem rootStep_sq (a : ℕ) {x : ℕ} (hx : 0 < x) :
    a < (rootStep a x)^2 := by
  have h : a < (a/x + 1) * x := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hx
  have h₀ : a/x + 1 + x ≤ 2 * rootStep a x := by unfold rootStep; omega
  have h₁ : ((a/x + 1 + x : ℕ) : ℝ) ≤ 2 * (rootStep a x : ℝ) := by exact_mod_cast h₀
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  apply h.trans_le
  have h₃ : (↑(a/x + 1 : ℕ) : ℝ) * x ≤ (rootStep a x : ℝ)^2 := by
    rw [Nat.cast_add] at h₂
    linarith only [h₂, sq_nonneg ((↑(a/x + 1 : ℕ) : ℝ) - x)]
  exact_mod_cast h₃

theorem rootStep_pos (a x : ℕ) : 0 < rootStep a x := by
  unfold rootStep
  exact Nat.div_pos (Nat.le_add_left _ _) (by decide)

/-- Extend a lower guess for the square root by a power of two if it
still fits. -/
@[expose] def rootBit (v x y : ℕ) : ℕ :=
  let z := x*y
  if z*z ≤ v then z else x

/-- Three steps from a power-of-two seed. The search tests nine bits
of the exponent. Arguments outside this range still have a valid bound. -/
@[expose] def rootBound (a b : ℕ) : ℕ :=
  let v := a/b
  let x := rootBit v 1 (2^256)
  let x := rootBit v x (2^128)
  let x := rootBit v x (2^64)
  let x := rootBit v x (2^32)
  let x := rootBit v x (2^16)
  let x := rootBit v x (2^8)
  let x := rootBit v x (2^4)
  let x := rootBit v x (2^2)
  let x := 2 * rootBit v x 2
  rootStep v (rootStep v (rootStep v x))

theorem rootUp_le_rootBound (a b : ℕ) : rootUp a b ≤ rootBound a b := by
  apply Nat.succ_le_of_lt
  exact Nat.sqrt_lt'.mpr (rootStep_sq _ (rootStep_pos _ _))

end LiebAll.Cycles
