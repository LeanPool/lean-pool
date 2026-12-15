/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
module

public import LeanPool.BellmanForest
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_bellmanConstant_eq_two :
    BellmanForest.bellmanConstant = 2 := BellmanForest.bellmanConstant_eq_two

public theorem problem_escapeLength_two :
    BellmanForest.EscapeLength 2 := BellmanForest.escapeLength_two
