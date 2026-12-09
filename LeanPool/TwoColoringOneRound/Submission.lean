/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TwoColoringOneRound.MainResults
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_pStar_ge_23879 :
    ENNReal.ofReal (23879 / 100000) ≤ Distributed2Coloring.ClassicalAlgorithm.pStar :=
  _root_.Distributed2Coloring.pStar_ge_23879

public theorem problem_pStar_lt_24118 :
    Distributed2Coloring.ClassicalAlgorithm.pStar < ENNReal.ofReal (24118 / 100000) :=
  _root_.Distributed2Coloring.pStar_lt_24118
