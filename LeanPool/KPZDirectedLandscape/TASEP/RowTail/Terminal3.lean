/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Chains
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal2
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Specialization of the diagonal tails to the signed entries of the
generic terminal determinant furnished by ARRAY. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem rowTail_bfps_entry_hasSum {N : ℕ} (t : ℝ≥0) (y : Config N)
    (x : Fin N → ℤ) (i j : Fin N) :
    HasSum (fun d : Fin i.val → ℕ => bfpsTerminal t y (x i.rev + (∑ k, d k : ℕ)) j)
      ((-1 : ℝ) ^ (N - 1 - j.val) * schutzF ((j.val : ℤ) - i.rev.val) t (x i.rev - y.val j)) := by
  have he : (j.val : ℤ) - (N - 1 : ℕ) + i.val = (j.val : ℤ) - i.rev.val := by
    have := i.isLt
    simp only [Fin.val_rev]
    omega
  have hx (a : ℕ) : x i.rev + a - y.val j = x i.rev - y.val j + a := by omega
  simpa only [bfpsTerminal, hx, he] using
    (rowTail_schutzF_hasSum i.val ((j.val : ℤ) - (N - 1 : ℕ)) t
      (x i.rev - y.val j)).mul_left ((-1 : ℝ) ^ (N - 1 - j.val))

open Classical in
theorem rowTail_bfps_entry_summable_norm {N : ℕ} (t : ℝ≥0) (y : Config N)
    (x : Fin N → ℤ) (i j : Fin N) :
    Summable (fun d : Fin i.val → ℕ => ‖bfpsTerminal t y (x i.rev + (∑ k, d k : ℕ)) j‖) := by
  have hx (a : ℕ) : x i.rev + a - y.val j = x i.rev - y.val j + a := by omega
  have hs := (rowTail_schutzF_summable_norm i.val ((j.val : ℤ) - (N - 1 : ℕ)) t
      (x i.rev - y.val j)).mul_left ‖(-1 : ℝ) ^ (N - 1 - j.val)‖
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
  rw [bfpsTerminal, hx]
  exact norm_mul_le _ _

open Classical in
theorem rowTail_bfps_terminal_weight {N : ℕ} (t : ℝ≥0) (y : Config N)
    (x : Fin N → ℤ) (d : RowTailIncrements N) :
    arrayTerminalWeight (bfpsTerminal t y) (rowTailArray x d) =
      (Matrix.of fun i j : Fin N => bfpsTerminal t y (x i.rev + (∑ k, d i k : ℕ)) j).det := by
  simp only [arrayTerminalWeight, rowTailArray_top]

end KPZDirectedLandscape.TASEP
