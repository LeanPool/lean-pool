/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200InnerMachine
import all Init.Data.List.Sort.Basic

/-! # Stable, explicitly metered native integer ranking -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3
variable {α : Type*}

/-- Stable merge with a meter incremented only when both heads are compared. -/
def mergeMeter (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let tail := mergeMeter le xs (y :: ys)
      (x :: tail.1, tail.2 + 1)
    else
      let tail := mergeMeter le (x :: xs) ys
      (y :: tail.1, tail.2 + 1)

/-- Exact stable output with at most one comparison per incoming item. -/
theorem mergeMeter_spec (le : α → α → Bool) (xs ys : List α) :
    (mergeMeter le xs ys).1 = List.merge xs ys le ∧
      (mergeMeter le xs ys).2 ≤ xs.length + ys.length :=
  by
  induction xs, ys using mergeMeter.induct le with
  | case1 ys => simp [mergeMeter]
  | case2 x xs => simp [mergeMeter]
  | case3 x xs y ys e ih =>
    have bd := ih.2
    simp only [List.length_cons] at bd
    simp [mergeMeter, e, ih.1]
    omega
  | case4 x xs y ys e ih =>
    have bd := ih.2
    simp only [List.length_cons] at bd
    simp [mergeMeter, e, ih.1]
    omega

/-- Mirror the native stable split-in-two exactly, so ties between equal
probability integers are not reordered when replacing its comparator by a meter. -/
def sortMeter (le : α → α → Bool) (xs : List α) : List α × ℕ :=
  match xs with
  | [] => ([], 0)
  | [x] => ([x], 0)
  | a :: b :: l =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨a :: b :: l, rfl⟩
    have _leftLength : lr.1.val.length = (l.length + 3) / 2 := lr.1.property
    have _rightLength : lr.2.val.length = (l.length + 2) / 2 := lr.2.property
    let s := sortMeter le lr.1
    let t := sortMeter le lr.2
    let v := mergeMeter le s.1 t.1
    (v.1, s.2 + t.2 + v.2)
termination_by xs.length
decreasing_by all_goals (simp_all; omega)

/-- The checked original tie policy and a quadratic comparison budget.
Quadratic suffices at logarithmic block depth; no oracle for sorting costs is used. -/
theorem sortMeter_spec (le : α → α → Bool) (xs : List α) :
    (sortMeter le xs).1 = List.mergeSort xs le ∧ (sortMeter le xs).2 ≤ xs.length ^ 2 := by
  match xs with
  | [] => simp [sortMeter]
  | [x] => simp [sortMeter]
  |
  a :: b :: xs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩
    have hl : lr.1.val.length = ((xs.length + 2) + 1) / 2 := lr.1.property
    have hr : lr.2.val.length = (xs.length + 2) / 2 := lr.2.property
    have ln : lr.1.val.length + lr.2.val.length = (a :: b :: xs).length := by simp; omega
    have lp : 0 < lr.1.val.length := by omega
    have rp : 0 < lr.2.val.length := by omega
    have left := sortMeter_spec le lr.1.val
    have right := sortMeter_spec le lr.2.val
    have merge := mergeMeter_spec le (sortMeter le lr.1.val).1 (sortMeter le lr.2.val).1
    have ht :
      (mergeMeter le (sortMeter le lr.1.val).1 (sortMeter le lr.2.val).1).2 ≤
        lr.1.val.length + lr.2.val.length :=
      merge.2.trans_eq (by simp [left.1, right.1])
    constructor
    · rw [List.mergeSort]; unfold sortMeter
      change (mergeMeter le (sortMeter le lr.1.val).1 (sortMeter le lr.2.val).1).1 = _
      rw [merge.1, left.1, right.1]
    · unfold sortMeter
      change
        (sortMeter le lr.1.val).2 + (sortMeter le lr.2.val).2 +
            (mergeMeter le (sortMeter le lr.1.val).1 (sortMeter le lr.2.val).1).2 ≤
          _
      have h₁ := Nat.mul_le_mul_left lr.1.val.length (show 1 ≤ lr.2.val.length from rp)
      have h₂ := Nat.mul_le_mul_right lr.2.val.length (show 1 ≤ lr.1.val.length from lp)
      exact
        (show _ ≤ (lr.1.val.length + lr.2.val.length) ^ 2 by
              nlinarith [left.2, right.2]).trans_eq
          (congrArg (fun n : ℕ => n ^ 2) ln)
termination_by xs.length
decreasing_by all_goals (simp_all; omega)

end C200.Coding.InnerScan
