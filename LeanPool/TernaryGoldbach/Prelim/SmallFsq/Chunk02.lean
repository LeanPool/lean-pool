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

theorem chk_48 : ∀ n ∈ Ico 48 52, chkN n = true := by decide +kernel

theorem chk_52 : ∀ n ∈ Ico 52 56, chkN n = true := by decide +kernel

theorem chk_56 : ∀ n ∈ Ico 56 60, chkN n = true := by decide +kernel

theorem chk_60 : ∀ n ∈ Ico 60 64, chkN n = true := by decide +kernel

theorem chk_64 : ∀ n ∈ Ico 64 68, chkN n = true := by decide +kernel

theorem chk_68 : ∀ n ∈ Ico 68 72, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
