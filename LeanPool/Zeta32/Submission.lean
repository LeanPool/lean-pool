/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Zeta32.Final
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_one_zeta_two_zeta_three_linearIndependent :
    LinearIndependent ℚ ![1, riemannZeta 2, riemannZeta 3] :=
  _root_.Zeta32.one_zeta_two_zeta_three_linearIndependent
