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

theorem chk_72 : ∀ n ∈ Ico 72 76, chkN n = true := by decide +kernel

theorem chk_76 : ∀ n ∈ Ico 76 80, chkN n = true := by decide +kernel

theorem chk_80 : ∀ n ∈ Ico 80 84, chkN n = true := by decide +kernel

theorem chk_84 : ∀ n ∈ Ico 84 88, chkN n = true := by decide +kernel

theorem chk_88 : ∀ n ∈ Ico 88 92, chkN n = true := by decide +kernel

theorem chk_92 : ∀ n ∈ Ico 92 96, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
