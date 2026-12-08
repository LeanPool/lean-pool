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

theorem chk_24 : ∀ n ∈ Ico 24 28, chkN n = true := by decide +kernel

theorem chk_28 : ∀ n ∈ Ico 28 32, chkN n = true := by decide +kernel

theorem chk_32 : ∀ n ∈ Ico 32 36, chkN n = true := by decide +kernel

theorem chk_36 : ∀ n ∈ Ico 36 40, chkN n = true := by decide +kernel

theorem chk_40 : ∀ n ∈ Ico 40 44, chkN n = true := by decide +kernel

theorem chk_44 : ∀ n ∈ Ico 44 48, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
