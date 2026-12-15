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

theorem chk_120 : ∀ n ∈ Ico 120 124, chkN n = true := by decide +kernel

theorem chk_124 : ∀ n ∈ Ico 124 128, chkN n = true := by decide +kernel

theorem chk_128 : ∀ n ∈ Ico 128 132, chkN n = true := by decide +kernel

theorem chk_132 : ∀ n ∈ Ico 132 136, chkN n = true := by decide +kernel

theorem chk_136 : ∀ n ∈ Ico 136 140, chkN n = true := by decide +kernel

theorem chk_140 : ∀ n ∈ Ico 140 144, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
