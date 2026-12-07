/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Zeta5Irrational.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_irrational_five :
    ∃ (x : ℝ), Irrational x ∧ riemannZeta 5 = (↑x : ℂ) :=
  _root_.Zeta5Irrational.irrational_five
