/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal3
import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Multilinear2

/-! The terminal determinant on the product of diagonals. The row-wise
sums are the entries of the Schütz determinant in diagonal order. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem rowTail_terminal_hasSum {N : ℕ} (t : ℝ≥0) (y : Config N) (x : Fin N → ℤ) :
    HasSum (fun d : RowTailIncrements N =>
      arrayTerminalWeight (bfpsTerminal t y) (rowTailArray x d)) (schutzDet t y x) ∧
    Summable (fun d : RowTailIncrements N =>
      ‖arrayTerminalWeight (bfpsTerminal t y) (rowTailArray x d)‖) := by
  let f (i : Fin N) (d : Fin i.val → ℕ) (j : Fin N) : ℝ :=
    bfpsTerminal t y (x i.rev + (∑ k, d k : ℕ)) j
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (-1 : ℝ) ^ (N - 1 - j.val) * schutzF ((j.val : ℤ) - i.rev.val) t (x i.rev - y.val j)
  have h := rowTail_det_hasSum f M (rowTail_bfps_entry_hasSum t y x)
    (rowTail_bfps_entry_summable_norm t y x)
  rw [schutzDet_eq_rowTail_det t y x]
  simpa only [rowTail_bfps_terminal_weight] using h

end KPZDirectedLandscape.TASEP
