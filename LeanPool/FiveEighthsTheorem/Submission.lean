/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiveEighthsTheorem.Basic
meta import LeanPoolLinters.Challenge

/-! # The 5/8 theorem -/

challenge_pair

public theorem problem_commProb_le_five_eighths.{u} :
    ∀ (G : Type u) [Group G], ¬IsMulCommutative G → commProb G ≤ 5 / 8 :=
  _root_.FiveEighths.commProb_le_five_eighths
