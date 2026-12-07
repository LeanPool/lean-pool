/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EuclideanJordan.EuclideanJordan.FramePeirce
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_frameBlock_isInternal.{u_1} :
    ∀ {J : Type u_1} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
      [EuclideanJordan.EuclideanJordanAlgebra J] {n : ℕ}
      (F : EuclideanJordan.JordanFrame J n), DirectSum.IsInternal (EuclideanJordan.frameBlock F) :=
  _root_.EuclideanJordan.frameBlock_isInternal
