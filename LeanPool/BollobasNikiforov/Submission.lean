/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BollobasNikiforov.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_lambda1_sq_add_lambda2_sq_le.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Nontrivial V],
      G ≠ ⊤ →
        BollobasNikiforov.lambda1 G ^ 2 + BollobasNikiforov.lambda2 G ^ 2 ≤
          2 * (1 - 1 / (↑G.cliqueNum : ℝ)) * (↑G.edgeFinset.card : ℝ) :=
  _root_.BollobasNikiforov.lambda1_sq_add_lambda2_sq_le
