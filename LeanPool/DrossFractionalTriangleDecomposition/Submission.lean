/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DrossFractionalTriangleDecomposition.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_dross_fractional_flow_exact.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      9 * Fintype.card V ≤ 10 * G.minDegree →
        LeanPool.DrossFractionalTriangleDecomposition.FractionalTriangleDecomp G :=
  _root_.LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_flow_exact
