/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Zeta3Irrational.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_zeta3_irrational :
    ¬∃ (r : ℚ), (↑r : ℂ) = riemannZeta 3 :=
  _root_.LeanPool.Zeta3Irrational.zeta3_irrational
