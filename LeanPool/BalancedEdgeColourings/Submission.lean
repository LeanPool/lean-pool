/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BalancedEdgeColourings
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem1.{u_1} :
    ∀ {V : Type u_1} [Fintype V] {G : SimpleGraph V} {k : ℕ}
      (C : G.lineGraph.Coloring (Fin k)),
      (∀ (C' : G.lineGraph.Coloring (Fin k)),
          LeanPool.BalancedEdgeColourings.BklsPalomar.cost C ≤
            LeanPool.BalancedEdgeColourings.BklsPalomar.cost C') →
        ∀ {P Q : Finset (Fin k)},
          P.card = Q.card →
            LeanPool.BalancedEdgeColourings.BklsPalomar.numPal C P ≤
              LeanPool.BalancedEdgeColourings.BklsPalomar.numPal C Q + 2 :=
  _root_.LeanPool.BalancedEdgeColourings.BklsPalomar.theorem1

public theorem problem_theorem6.{u_1, u_2} :
    ∀ {V : Type u_1} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {κ : Type u_2} (c : Sym2 V → Fin 3) (key : V → κ),
      (∀ (v : V) (e e' : Sym2 V),
          e ∈ G.incidenceFinset v → e' ∈ G.incidenceFinset v → e ≠ e' → c e ≠ c e') →
        (∀ (u v : V),
            key u = key v →
              u ≠ v →
                G.degree u = G.degree v →
                  Finset.image c (G.incidenceFinset u) =
                      Finset.image c (G.incidenceFinset v) →
                    G.degree u = 3) →
          (∀ (u v w : V),
              key u = key v →
                key v = key w →
                  G.degree u = 3 →
                    G.degree v = 3 → G.degree w = 3 → u = v ∨ v = w ∨ u = w) →
            ∃ (col : Sym2 V → Fin 4),
              (∀ (v : V) (e e' : Sym2 V),
                  e ∈ G.incidenceFinset v →
                    e' ∈ G.incidenceFinset v → e ≠ e' → col e ≠ col e') ∧
                ∀ (u v : V),
                  u ≠ v →
                    key u = key v →
                      Finset.image col (G.incidenceFinset u) ≠
                        Finset.image col (G.incidenceFinset v) :=
  _root_.LeanPool.BalancedEdgeColourings.BklsPalomar.theorem6

public theorem problem_theorem10.{u_1} :
    ∀ {V : Type u_1} [Fintype V] {G : SimpleGraph V} {k : ℕ}
      [DecidableRel G.Adj],
      3 ≤ k →
        G.maxDegree ≤ k →
          (∀ d ≤ 2, Finset.card.{u_1} (α := V) {v : V | G.degree v = d} ≤ 1) →
            Finset.card.{u_1} (α := V) {v : V | G.degree v = 3} ≤ 2 →
              Finset.card.{u_1} (α := V) {v : V | G.degree v = 4} ≤ 2 →
                Finset.card.{u_1} (α := V) {v : V | G.degree v = k} ≤ 2 →
                  Finset.card.{u_1} (α := V) {v : V | G.degree v = k - 1} ≤ k + 1 →
                    (∀ (d : ℕ),
                        5 ≤ d →
                          d + 2 ≤ k →
                            (↑(Finset.card.{u_1} (α := V) {v : V | G.degree v = d}) : ℚ) ≤
                              ((↑d : ℚ) - 4) / ((↑d : ℚ) - 3) *
                                  Min.min (2 * (↑((k - 3).choose (d - 3)) : ℚ))
                                    (↑(k.choose d) : ℚ) -
                                2) →
                      ∃ (C : G.lineGraph.Coloring (Fin (k + 1))),
                        LeanPool.BalancedEdgeColourings.Balanced.IsStrong C :=
  _root_.LeanPool.BalancedEdgeColourings.BklsPalomar.theorem10

public theorem problem_corollary12.{u_1} :
    ∀ {V : Type u_1} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      √(2 * (↑(Fintype.card V) : ℝ)) + 4 ≤ (↑G.maxDegree : ℝ) →
        5 ≤ G.minDegree →
          ∀ {k : ℕ},
            (∀ (d : ℕ), Finset.card.{u_1} (α := V) {v : V | G.degree v = d} ≤ k.choose d) →
              (∀ k' < k,
                  ∃ (d : ℕ),
                    k'.choose d < Finset.card.{u_1} (α := V) {v : V | G.degree v = d}) →
                (∃ (C : G.lineGraph.Coloring (Fin (k + 1))),
                    LeanPool.BalancedEdgeColourings.Balanced.IsStrong C) ∧
                  ∀ (m : ℕ) (C : G.lineGraph.Coloring (Fin m)),
                    LeanPool.BalancedEdgeColourings.Balanced.IsStrong C → k ≤ m :=
  _root_.LeanPool.BalancedEdgeColourings.BklsPalomar.corollary12
