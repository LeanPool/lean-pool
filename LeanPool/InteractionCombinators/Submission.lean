/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.InteractionCombinators.Universality.Theorem1
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_universal :
    INet.Universal INet.Comb.system :=
  _root_.INet.Comb.universal

public theorem problem_universal_strict :
    INet.StrictlyUniversal INet.Comb.system :=
  _root_.INet.Comb.universal_strict
