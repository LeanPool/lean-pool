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

public import LeanPool.DynamicTimeWarping.Recurrence
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

/-!
# M2: basic properties of DTW

Assumptions are stated per theorem, and each theorem uses only what it needs:

* `DTW.dtw_nonneg`: `0 ≤ dtw` if `0 ≤ c`;
* `DTW.dtw_comm`: `dtw c x y m n = dtw c y x n m` if `c` is symmetric. Without symmetry,
  `DTW.dtw_flip` relates `dtw c x y m n` to `dtw (flip c) y x n m`;
* `DTW.dtw_self`: `dtw c x x m m = 0` if `0 ≤ c` and `c a a = 0`;
* `DTW.not_triangle_abs`: the triangle inequality fails for `c a b = |a - b|` on `ℝ`, even for
  sequences of equal length (three sequences of length 3). `DTW.not_triangle_sq` shows the
  same for `(a - b)²`.
-/

@[expose] public section

namespace DTW

section General

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
  (C : ℕ → ℕ → β)

theorem table_nonneg (hC : ∀ i j, 0 ≤ C i j) (i j : ℕ) : 0 ≤ table C i j := by
  fun_induction table C i j with
  | case1 => exact hC _ _
  | case2 i ih => exact add_nonneg ih (hC _ _)
  | case3 j ih => exact add_nonneg ih (hC _ _)
  | case4 i j ih₁ ih₂ ih₃ => exact add_nonneg (le_min ih₁ (le_min ih₂ ih₃)) (hC _ _)

omit [IsOrderedAddMonoid β] in
/-- Transposing the cell cost transposes the table. -/
theorem table_transpose (i j : ℕ) : table C i j = table (fun a b => C b a) j i := by
  fun_induction table C i j with
  | case1 => simp [table]
  | case2 i ih => simp [table, ih]
  | case3 j ih => simp [table, ih]
  | case4 i j ih₁ ih₂ ih₃ =>
    simp only [table, ih₁, ih₂, ih₃]
    rw [min_comm (table (fun a b => C b a) (j + 1) i)]

theorem table_diag_le (h0 : ∀ i, C i i = 0) (i : ℕ) : table C i i ≤ 0 := by
  induction i with
  | zero => simp [table, h0]
  | succ i ih =>
    calc table C (i + 1) (i + 1)
        ≤ table C i i + C (i + 1) (i + 1) := table_succ_succ_le C i i
      _ ≤ 0 := by rw [h0, add_zero]; exact ih

end General

variable {α : Type*} (c : α → α → ℝ) (x y : ℕ → α)

/-! ### Nonnegativity -/

/-- **M2.** DTW is nonnegative when the local cost is. -/
theorem dtw_nonneg (hc : ∀ a b, 0 ≤ c a b) (m n : ℕ) : 0 ≤ dtw c x y m n :=
  table_nonneg _ (fun _ _ => hc _ _) m n

/-! ### Symmetry -/

/-- Swapping the two sequences corresponds to flipping the cost. -/
theorem dtw_flip (m n : ℕ) : dtw c x y m n = dtw (flip c) y x n m :=
  table_transpose _ m n

/-- **M2.** DTW is symmetric when the local cost is. -/
theorem dtw_comm (hc : ∀ a b, c a b = c b a) (m n : ℕ) : dtw c x y m n = dtw c y x n m := by
  have : flip c = c := funext₂ fun a b => hc b a
  rw [dtw_flip, this]

/-! ### Identity -/

/-- **M2.** `DTW(x, x) = 0` for a nonnegative cost vanishing on the diagonal. -/
theorem dtw_self (hc : ∀ a b, 0 ≤ c a b) (h0 : ∀ a, c a a = 0) (m : ℕ) : dtw c x x m m = 0 :=
  le_antisymm (table_diag_le _ (fun _ => h0 _) m) (dtw_nonneg c x x hc m m)

/-! ### Failure of the triangle inequality -/

section Counterexample

/-- `x = (0, 0, 0)`. -/
def cexX : ℕ → ℝ := fun _ => 0

/-- `y = (0, 0, 1)`. -/
def cexY : ℕ → ℝ := fun i => if i = 2 then 1 else 0

/-- `z = (0, 1, 1)`. -/
def cexZ : ℕ → ℝ := fun i => if i = 0 then 0 else 1

/-- The absolute-difference cost on `ℝ`. -/
def absCost (a b : ℝ) : ℝ := |a - b|

/-- The squared-difference cost on `ℝ`. -/
def sqCost (a b : ℝ) : ℝ := (a - b) ^ 2

theorem dtw_abs_cexX_cexZ : dtw absCost cexX cexZ 2 2 = 2 := by
  norm_num only [dtw, table, localCost, absCost, cexX, cexZ, min_def, ite_true, ite_false]

theorem dtw_abs_cexX_cexY : dtw absCost cexX cexY 2 2 = 1 := by
  norm_num only [dtw, table, localCost, absCost, cexX, cexY, min_def, ite_true, ite_false]

theorem dtw_abs_cexY_cexZ : dtw absCost cexY cexZ 2 2 = 0 := by
  norm_num only [dtw, table, localCost, absCost, cexY, cexZ, min_def, ite_true, ite_false]

theorem dtw_sq_cexX_cexZ : dtw sqCost cexX cexZ 2 2 = 2 := by
  norm_num only [dtw, table, localCost, sqCost, cexX, cexZ, min_def, ite_true, ite_false]

theorem dtw_sq_cexX_cexY : dtw sqCost cexX cexY 2 2 = 1 := by
  norm_num only [dtw, table, localCost, sqCost, cexX, cexY, min_def, ite_true, ite_false]

theorem dtw_sq_cexY_cexZ : dtw sqCost cexY cexZ 2 2 = 0 := by
  norm_num only [dtw, table, localCost, sqCost, cexY, cexZ, min_def, ite_true, ite_false]

/-- **M2.** DTW with cost `|a - b|` violates the triangle inequality, already for three real
sequences of length 3: `DTW(x,z) = 2 > 1 = DTW(x,y) + DTW(y,z)`. -/
theorem not_triangle_abs :
    ¬ ∀ (x y z : ℕ → ℝ) (m : ℕ),
      dtw absCost x z m m ≤ dtw absCost x y m m + dtw absCost y z m m := by
  intro h
  have := h cexX cexY cexZ 2
  rw [dtw_abs_cexX_cexZ, dtw_abs_cexX_cexY, dtw_abs_cexY_cexZ] at this
  norm_num at this

/-- **M2.** The same counterexample works for the squared cost `(a - b)²`. -/
theorem not_triangle_sq :
    ¬ ∀ (x y z : ℕ → ℝ) (m : ℕ),
      dtw sqCost x z m m ≤ dtw sqCost x y m m + dtw sqCost y z m m := by
  intro h
  have := h cexX cexY cexZ 2
  rw [dtw_sq_cexX_cexZ, dtw_sq_cexX_cexY, dtw_sq_cexY_cexZ] at this
  norm_num at this

end Counterexample

end DTW

end
