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

theorem chk_192 : ∀ n ∈ Ico 192 196, chkN n = true := by decide +kernel

theorem chk_196 : ∀ n ∈ Ico 196 200, chkN n = true := by decide +kernel

theorem blk_0 : ∑ k ∈ Ico 0 250, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.267402529923521 := by
  decide +kernel

theorem blk_1 : ∑ k ∈ Ico 250 500, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.001210860054547 := by
  decide +kernel

theorem blk_2 : ∑ k ∈ Ico 500 750, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000394161677598 := by
  decide +kernel

theorem blk_3 : ∑ k ∈ Ico 750 1000, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000203413072564 := by
  decide +kernel

end TernaryGoldbach.Prelim.Small
