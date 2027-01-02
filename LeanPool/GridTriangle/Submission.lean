/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module
public import LeanPool.GridTriangle
meta import LeanPoolLinters.Challenge

/-! # The largest triangle cut out by three grid lines -/

challenge_pair

public theorem resta_maximum (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest (Grid.areas n) ((((n : ℚ) - 2)^2 + 1)^2) := by
  exact Grid.resta_maximum n hn
