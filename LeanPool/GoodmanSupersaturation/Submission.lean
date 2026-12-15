/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GoodmanSupersaturation.Goodman
public import LeanPool.GoodmanSupersaturation.RamseyNumber
public import LeanPool.GoodmanSupersaturation.Supersaturation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_goodman_within.{u_1} :
    ∀ {V : Type u_1} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V),
      2 * (G.cliqueCountIn S 3 + Gᶜ.cliqueCountIn S 3) +
          ∑ v ∈ S, G.degreeWithin S v * Gᶜ.degreeWithin S v =
        2 * S.card.choose 3 :=
  _root_.SimpleGraph.goodman_within

public theorem problem_goodman_bound.{u_1} :
    ∀ {V : Type u_1} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      [Fintype V],
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 5) ≤
        24 * ((G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card) :=
  _root_.SimpleGraph.goodman_bound

public theorem problem_goodman_eq.{u_1} :
    ∀ {V : Type u_1} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      [Fintype V] {k : ℕ},
      G.IsRegularOfDegree k →
        Fintype.card V = 2 * k + 1 →
          24 * HAdd.hAdd (α := ℤ) (↑(G.cliqueFinset 3).card : ℤ) (↑(Gᶜ.cliqueFinset 3).card : ℤ) =
            (↑(Fintype.card V) : ℤ) * ((↑(Fintype.card V) : ℤ) - 1) *
              ((↑(Fintype.card V) : ℤ) - 5) :=
  _root_.SimpleGraph.IsRegularOfDegree.goodman_eq

public theorem problem_supersaturation.{u_1} :
    ∀ {V : Type u_1} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {k l : ℕ},
      1 ≤ k →
        1 ≤ l →
          3 ≤ k + l →
            ∀ (S : Finset V),
              0 < (↑S.card : ℝ) + 1 - 2 ^ (k + l - 3) →
                SimpleGraph.supersaturationBound k l ((↑S.card : ℝ) + 1 - 2 ^ (k + l - 3)) ≤
                    (↑(G.cliqueCountIn S k) : ℝ) ∨
                  SimpleGraph.supersaturationBound l k ((↑S.card : ℝ) + 1 - 2 ^ (k + l - 3)) ≤
                    (↑(Gᶜ.cliqueCountIn S l) : ℝ) :=
  _root_.SimpleGraph.supersaturation

public theorem problem_choose_le_card_cliqueFinset_add_mul_choose_ramseyNumber.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {t : ℕ},
      SimpleGraph.ramseyNumber ![t, t] ≤ Fintype.card V →
        (Fintype.card V).choose t ≤
          ((G.cliqueFinset t).card + (Gᶜ.cliqueFinset t).card) *
            (SimpleGraph.ramseyNumber ![t, t]).choose t :=
  _root_.SimpleGraph.choose_le_card_cliqueFinset_add_mul_choose_ramseyNumber
