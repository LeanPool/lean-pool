/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ExpChaotic.Results
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_devaney_chaotic :
    ExpChaotic.IsDevaneyChaotic Complex.exp :=
  _root_.ExpChaotic.devaney_chaotic

public theorem problem_juliaSet_exp :
    ExpChaotic.juliaSet Complex.exp = Set.univ :=
  _root_.ExpChaotic.juliaSet_exp
