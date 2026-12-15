/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.IndependentDominationCKKO
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_independentDominationEven.{u_1} :
    ∀ {V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < G.minDegree →
        Even G.maxDegree →
          have D := G.maxDegree;
          have i := G.indepDominationNumber;
          have n := Fintype.card V;
          (D + 2) ^ 2 * i ≤ (D ^ 2 + 4) * n :=
  _root_.IndependentDominationCKKO.independentDominationEven

public theorem problem_independentDominationOdd.{u_1} :
    ∀ {V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < G.minDegree →
        Odd G.maxDegree →
          have D := G.maxDegree;
          have i := G.indepDominationNumber;
          have n := Fintype.card V;
          (D + 1) * (D + 3) * i ≤ (D ^ 2 + 3) * n :=
  _root_.IndependentDominationCKKO.independentDominationOdd
