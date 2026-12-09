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

theorem chk_0 : ∀ n ∈ (Ico 0 4).erase 2, chkN n = true := by decide +kernel

theorem chk_4 : ∀ n ∈ Ico 4 8, chkN n = true := by decide +kernel

theorem chk_8 : ∀ n ∈ Ico 8 12, chkN n = true := by decide +kernel

theorem chk_12 : ∀ n ∈ Ico 12 16, chkN n = true := by decide +kernel

theorem chk_16 : ∀ n ∈ Ico 16 20, chkN n = true := by decide +kernel

theorem chk_20 : ∀ n ∈ Ico 20 24, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
