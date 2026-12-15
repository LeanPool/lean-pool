/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallFsq.Checker

/-! # Kernel checks for a block of the squarefree-sum certificate -/

@[expose] public section

open Finset

namespace TernaryGoldbach.Prelim.Small

theorem blk_4 : ∑ k ∈ Ico 1000 1250, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000120212568379 := by
  decide +kernel

theorem blk_5 : ∑ k ∈ Ico 1250 1500, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000083056752555 := by
  decide +kernel

theorem blk_6 : ∑ k ∈ Ico 1500 1750, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000056372472530 := by
  decide +kernel

theorem blk_7 : ∑ k ∈ Ico 1750 2000, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000043287094198 := by
  decide +kernel

theorem blk_8 : ∑ k ∈ Ico 2000 2250, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000033681963827 := by
  decide +kernel

theorem blk_9 : ∑ k ∈ Ico 2250 2500, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000027485319689 := by
  decide +kernel

end TernaryGoldbach.Prelim.Small
