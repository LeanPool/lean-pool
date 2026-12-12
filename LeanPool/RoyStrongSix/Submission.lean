/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RoyStrongSix.M2.Final
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_strongSixExponentials :
    LeanPool.StrongSix.StrongSixExponentials :=
  _root_.LeanPool.StrongSix.M2.strongSixExponentials

public theorem problem_waldschmidtTheorem1 :
    LeanPool.StrongSix.Roy.WaldschmidtTheorem1 :=
  _root_.LeanPool.StrongSix.M2.waldschmidtTheorem1

public theorem problem_multEst_of_isAlgClosed.{u_1} :
    ∀ {K : Type u_1} [Field K] [CharZero K] [IsAlgClosed K],
      LeanPool.StrongSix.Thm1.MultEst K :=
  _root_.LeanPool.StrongSix.M2.multEst_of_isAlgClosed
