/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KaltonRoberts.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_KR_constant_lt :
    KaltonRoberts.krConstant < 9919 / 500 :=
  _root_.KaltonRoberts.KR_constant_lt
