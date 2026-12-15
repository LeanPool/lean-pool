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

theorem blk_10 : ∑ k ∈ Ico 2500 2750, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000021766144379 := by
  decide +kernel

theorem blk_11 : ∑ k ∈ Ico 2750 2998, cq (k + 3) / ((k + 3 : ℕ) : ℚ) ^ 2 ≤ 0.000018153962485 := by
  decide +kernel

end TernaryGoldbach.Prelim.Small
