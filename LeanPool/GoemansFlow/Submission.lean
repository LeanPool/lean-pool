/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GoemansFlow.Counterexample
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_goemans_cost_conjecture_false :
    ¬GoemansFlow.GoemansCostConjectureFull ℚ :=
  _root_.GoemansFlow.goemans_cost_conjecture_false
