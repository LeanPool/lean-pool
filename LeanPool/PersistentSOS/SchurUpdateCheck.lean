/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

/-!
# Boolean checks for fraction-free Schur updates

The checker traverses the selected rows and compares integer entries.
The soundness lemma turns a successful check into the corresponding
entrywise equalities.
-/

@[expose] public section

namespace PersistentSOS

/-- Check all columns in the rows selected by `row` for one Schur update. -/
def checkIntegerSchurRows {n m : Nat} (row : Fin m → Fin n)
    (A : Fin (n + 1) → Fin (n + 1) → Int) (B : Fin n → Fin n → Int) (p : Int) : Bool :=
  let pivot := A 0 0
  (List.finRange m).all fun r =>
    let i := row r
    let column := A i.succ 0
    (List.finRange n).all fun j =>
      p * B i j == pivot * A i.succ j.succ - column * A 0 j.succ

/-- A successful row check proves the fraction-free Schur identity at each selected entry. -/
theorem integerSchurRows_of_check {n m : Nat} (row : Fin m → Fin n)
    {A : Fin (n + 1) → Fin (n + 1) → Int} {B : Fin n → Fin n → Int} {p : Int}
    (h : checkIntegerSchurRows row A B p = true) (r : Fin m) (j : Fin n) :
    p * B (row r) j = A 0 0 * A (row r).succ j.succ - A (row r).succ 0 * A 0 j.succ := by
  have rowCheck := List.all_eq_true.mp h r (List.mem_finRange r)
  exact beq_iff_eq.mp (List.all_eq_true.mp rowCheck j (List.mem_finRange j))

/-- Checks of adjacent row intervals combine into a check of their union. -/
theorem checkIntegerSchurRows_of_split {n leftSize rightSize : Nat}
    {row : Fin (leftSize + rightSize) → Fin n}
    {A : Fin (n + 1) → Fin (n + 1) → Int} {B : Fin n → Fin n → Int} {p : Int}
    (leftCheck : checkIntegerSchurRows (fun i => row (Fin.castAdd rightSize i)) A B p = true)
    (rightCheck : checkIntegerSchurRows (fun i => row (Fin.natAdd leftSize i)) A B p = true) :
    checkIntegerSchurRows row A B p = true := by
  refine List.all_eq_true.mpr (Fin.addCases (m := leftSize) (n := rightSize) ?_ ?_)
  · intro i _
    exact List.all_eq_true.mp leftCheck i (List.mem_finRange i)
  · intro i _
    exact List.all_eq_true.mp rightCheck i (List.mem_finRange i)

end PersistentSOS
