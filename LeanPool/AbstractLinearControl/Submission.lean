/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AbstractLinearControl.ZeroClass
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_zero_class.{u_1, u_2, u_3} :
    ∀ {𝕜 : Type u_1} [ RCLike 𝕜] {X : Type u_2} [ NormedAddCommGroup X]
      [ NormedSpace 𝕜 X] {U : Type u_3} [ NormedAddCommGroup U]
      [ NormedSpace 𝕜 U] [CompleteSpace X] (S : AbstractLinearControl.ALCS 𝕜 X U ⊤),
      S.IsZeroClass :=
  _root_.AbstractLinearControl.ALCS.zero_class
