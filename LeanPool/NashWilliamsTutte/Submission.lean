/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NashWilliamsTutte.Theorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_tree_packing.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) (k : ℕ),
      (∃ (T : Fin k → SimpleGraph V),
          (∀ (i : Fin k), T i ≤ G ∧ (T i).IsTree) ∧
            Pairwise fun (i j : Fin k) ↦ Disjoint (T i) (T j)) ↔
        ∀ (f : V → V),
          k * ((Finset.image f Finset.univ).card - 1) ≤
            (G ⊓ SimpleGraph.comap f ⊤).edgeSet.ncard :=
  _root_.NashWilliamsTutte.tree_packing

public theorem problem_arboricity.{u_1} :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V) (k : ℕ),
      (∃ (F : Fin k → SimpleGraph V),
          (∀ (i : Fin k), F i ≤ G ∧ (F i).IsAcyclic) ∧ G = ⨆ (i : Fin k), F i) ↔
        ∀ (S : Finset V),
          S.Nonempty → (SimpleGraph.induce (↑S : Set V) G).edgeSet.ncard ≤ k * (S.card - 1) :=
  _root_.NashWilliamsTutte.arboricity
