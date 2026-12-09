/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ErdosGinzburgZiv.EGZ.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem_1_2 :
    ∀ (d : ℕ), 0 < d → EGZ.MainAsymptotic d :=
  _root_.EGZ.theorem_1_2

public theorem problem_main_upper_bound :
    ∀ (d : ℕ), 0 < d → EGZ.MainUpperBound d :=
  _root_.EGZ.main_upper_bound
