/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BooleanMultiplication.N4.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mc_mul_four :
    MC(UnrestrictedBooleanMul.Mul 4) = 9 :=
  _root_.UnrestrictedBooleanMul.N4.mc_mul_four
