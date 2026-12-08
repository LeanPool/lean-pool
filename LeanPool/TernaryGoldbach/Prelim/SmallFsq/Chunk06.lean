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

theorem chk_144 : ∀ n ∈ Ico 144 148, chkN n = true := by decide +kernel

theorem chk_148 : ∀ n ∈ Ico 148 152, chkN n = true := by decide +kernel

theorem chk_152 : ∀ n ∈ Ico 152 156, chkN n = true := by decide +kernel

theorem chk_156 : ∀ n ∈ Ico 156 160, chkN n = true := by decide +kernel

theorem chk_160 : ∀ n ∈ Ico 160 164, chkN n = true := by decide +kernel

theorem chk_164 : ∀ n ∈ Ico 164 168, chkN n = true := by decide +kernel

end TernaryGoldbach.Prelim.Small
