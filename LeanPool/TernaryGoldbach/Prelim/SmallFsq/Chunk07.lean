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

theorem chk_168 : ∀ n ∈ Ico 168 172, chkN n = true := by decide +kernel

theorem chk_172 : ∀ n ∈ Ico 172 176, chkN n = true := by decide +kernel

theorem chk_176 : ∀ n ∈ Ico 176 180, chkN n = true := by decide +kernel

theorem chk_180 : ∀ n ∈ Ico 180 184, chkN n = true := by decide +kernel

theorem chk_184 : ∀ n ∈ Ico 184 188, chkN n = true := by decide +kernel

theorem chk_188 : ∀ n ∈ Ico 188 192, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
