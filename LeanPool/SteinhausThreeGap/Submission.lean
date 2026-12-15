/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SteinhausThreeGap.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_three_gap_card_le_three :
    ∀ (a : ℝ) (N : ℕ), (SteinhausThreeGap.gaps a N).toFinset.card ≤ 3 :=
  _root_.SteinhausThreeGap.three_gap_card_le_three
