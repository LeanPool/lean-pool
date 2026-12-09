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

theorem chk_96 : ∀ n ∈ Ico 96 100, chkN n = true := by decide +kernel

theorem chk_100 : ∀ n ∈ Ico 100 104, chkN n = true := by decide +kernel

theorem chk_104 : ∀ n ∈ Ico 104 108, chkN n = true := by decide +kernel

theorem chk_108 : ∀ n ∈ Ico 108 112, chkN n = true := by decide +kernel

theorem chk_112 : ∀ n ∈ Ico 112 116, chkN n = true := by decide +kernel

theorem chk_116 : ∀ n ∈ Ico 116 120, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
