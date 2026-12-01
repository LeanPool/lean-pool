/-
Copyright (c) 2026 Srihari Maruthachalam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Srihari Maruthachalam
-/

/-
Adapted for Lean Pool from harimaruthachalam/dtw-lean at a2b27a4d28965858c655494963467ed94922ec1a.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

/- The upstream MIT license notice is reproduced in LeanPool/DynamicTimeWarping.lean. -/

module

public import LeanPool.DynamicTimeWarping.Defs

/-!
# An executable row-by-row DTW, proved equal to the specification

`DTW.table` is the specification: a recursive definition that is exponential if evaluated
naively. Here we give the standard row-by-row dynamic program, which keeps one row of
`n + 1` values and performs `O(1)` work per cell, for `O((m + 1) * (n + 1))` operations on sequences
with last indices `m` and `n`. The operation count is informal. The recursive row and list
traversals also use call frames.

* `DTW.firstRow C n = [D(0,0), …, D(0,n)]`;
* `DTW.stepRow c prev` turns row `i` into row `i + 1`, where `c j = C (i+1) j`;
* `DTW.rows C n i` is row `i`, and `DTW.dtwFast C m n` reads off `D(m,n)`.

Main result: `DTW.dtwFast_eq_table : dtwFast C m n = table C m n`, for every cell cost in
every linearly ordered additive commutative monoid. Over a computable `β` (`ℤ`, `ℚ`, `ℕ`) the
implementation runs: see the `decide` checks at the end, which recompute the M2 counterexample.
-/

@[expose] public section

namespace DTW

variable {β : Type*} [AddCommMonoid β] [LinearOrder β]

/-- Helper for the first row: emits `D(0,j), …, D(0,j+k-1)` given `acc = D(0,j-1)`. -/
def firstRowAux (C : ℕ → ℕ → β) : ℕ → β → ℕ → List β
  | _, _, 0 => []
  | j, acc, k + 1 => (acc + C 0 j) :: firstRowAux C (j + 1) (acc + C 0 j) k

/-- The first row `[D(0,0), …, D(0,n)]`. -/
def firstRow (C : ℕ → ℕ → β) (n : ℕ) : List β :=
  C 0 0 :: firstRowAux C 1 (C 0 0) n

/-- Helper for one row update. `left` is the value just computed to the left; the list starts at
the previous row's entry diagonally below-left. -/
def stepRowAux (c : ℕ → β) : ℕ → β → List β → List β
  | j, left, d :: u :: rest =>
      (min d (min u left) + c j) :: stepRowAux c (j + 1) (min d (min u left) + c j) (u :: rest)
  | _, _, _ => []

/-- One row update: from row `i` (as a list) to row `i + 1`, where `c j = C (i+1) j`. -/
def stepRow (c : ℕ → β) : List β → List β
  | [] => []
  | p₀ :: rest => (p₀ + c 0) :: stepRowAux c 1 (p₀ + c 0) (p₀ :: rest)

/-- Row `i` of the DP table, computed iteratively. -/
def rows (C : ℕ → ℕ → β) (n : ℕ) : ℕ → List β
  | 0 => firstRow C n
  | i + 1 => stepRow (C (i + 1)) (rows C n i)

/-- The executable DTW value `D(m,n)`. -/
def dtwFast (C : ℕ → ℕ → β) (m n : ℕ) : β :=
  (rows C n m).getD n 0

/-! ### Correctness -/

theorem firstRowAux_eq (C : ℕ → ℕ → β) (j k : ℕ) :
    firstRowAux C (j + 1) (table C 0 j) k = (List.range' (j + 1) k).map (table C 0) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have h : table C 0 j + C 0 (j + 1) = table C 0 (j + 1) := by simp [table]
    rw [firstRowAux, h, ih, List.range'_succ]
    rfl

theorem firstRow_eq (C : ℕ → ℕ → β) (n : ℕ) :
    firstRow C n = (List.range (n + 1)).map (table C 0) := by
  have h := firstRowAux_eq C 0 n
  simp only [table] at h
  rw [firstRow, h, List.range_eq_range', List.range'_succ]
  simp [table]

theorem stepRowAux_eq (C : ℕ → ℕ → β) (i j k : ℕ) :
    stepRowAux (C (i + 1)) (j + 1) (table C (i + 1) j)
        (table C i j :: (List.range' (j + 1) k).map (table C i)) =
      (List.range' (j + 1) k).map (table C (i + 1)) := by
  induction k generalizing j with
  | zero => simp [stepRowAux]
  | succ k ih =>
    have h : min (table C i j) (min (table C i (j + 1)) (table C (i + 1) j)) +
        C (i + 1) (j + 1) = table C (i + 1) (j + 1) := by rw [table]
    rw [List.range'_succ, List.map_cons, List.map_cons, stepRowAux, h, ih (j + 1)]

theorem stepRow_eq (C : ℕ → ℕ → β) (i n : ℕ) :
    stepRow (C (i + 1)) ((List.range (n + 1)).map (table C i)) =
      (List.range (n + 1)).map (table C (i + 1)) := by
  have h0 : table C i 0 + C (i + 1) 0 = table C (i + 1) 0 := by simp [table]
  have hr : List.range (n + 1) = 0 :: List.range' 1 n := by
    rw [List.range_eq_range', List.range'_succ]
  rw [hr, List.map_cons, List.map_cons, stepRow, h0]
  congr 1
  exact stepRowAux_eq C i 0 n

theorem rows_eq (C : ℕ → ℕ → β) (n i : ℕ) :
    rows C n i = (List.range (n + 1)).map (table C i) := by
  induction i with
  | zero => exact firstRow_eq C n
  | succ i ih => rw [rows, ih, stepRow_eq]

/-- **Correctness of the executable DTW.** -/
theorem dtwFast_eq_table (C : ℕ → ℕ → β) (m n : ℕ) : dtwFast C m n = table C m n := by
  rw [dtwFast, rows_eq]
  simp [List.getD_eq_getElem?_getD]

/-- For real sequences, the executable DP computes `dtw`. -/
theorem dtwFast_localCost {α : Type*} (c : α → α → ℝ) (x y : ℕ → α) (m n : ℕ) :
    dtwFast (localCost c x y) m n = dtw c x y m n :=
  dtwFast_eq_table _ m n

/-! ### It runs: the M2 counterexample, recomputed over `ℤ` by evaluation -/

section Examples

/-- `|a - b|` on integer sequences given as lists (out-of-range entries read as `0`). -/
def absCostZ (x y : List ℤ) : ℕ → ℕ → ℤ := fun i j => |x.getD i 0 - y.getD j 0|

example : dtwFast (absCostZ [0, 0, 0] [0, 1, 1]) 2 2 = 2 := by decide
example : dtwFast (absCostZ [0, 0, 0] [0, 0, 1]) 2 2 = 1 := by decide
example : dtwFast (absCostZ [0, 0, 1] [0, 1, 1]) 2 2 = 0 := by decide

end Examples

end DTW

end
