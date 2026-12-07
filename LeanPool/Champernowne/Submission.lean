/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Champernowne.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_champernowne_normal :
    ∀ (b : ℕ), 2 ≤ b → Champernowne.IsNormalSequence b (Champernowne.champDigit b) :=
  _root_.Champernowne.champernowne_normal
