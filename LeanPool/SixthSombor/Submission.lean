/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Finset SimpleGraph SixthSombor

public theorem problem_connected_problem :
    ∀ (V : Type) [Fintype V]
      (n : ℕ) (_ : 3 ≤ n) (_ : Fintype.card V = n),
      ∃! k : ℕ,
        (1 ≤ k ∧ k < n ∧ ∀ j : ℕ, 1 ≤ j → j < n →
          StatementCheck.answer n j ≤ StatementCheck.answer n k) ∧
        (∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
          G.Connected ∧ StatementCheck.index G = StatementCheck.answer n k) ∧
        (∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
          StatementCheck.index G ≤ StatementCheck.answer n k ∧
          (StatementCheck.index G = StatementCheck.answer n k ↔ ∃ H : Finset V, H.card = k ∧
            ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (u ∈ H ∨ v ∈ H))) :=
  SixthSombor.StatementCheck.connected_problem

public theorem problem_maximum :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {b : ℕ} (_ : 3 ≤ Fintype.card V) (_ : Best (Fintype.card V) b),
      SO6 G ≤ value (Fintype.card V) b ∧
      (SO6 G = value (Fintype.card V) b ↔ ∃ H : Finset V, H.card = b ∧ IsSplit G H) :=
  SixthSombor.maximum

public theorem problem_unique_maximizer :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {W : Type} [Fintype W] (K : SimpleGraph W)
      [DecidableRel K.Adj] (_ : 3 ≤ Fintype.card V) (_ : Fintype.card V = Fintype.card W)
      (_ : ∀ (L : SimpleGraph V) [DecidableRel L.Adj], L.Connected → SO6 L ≤ SO6 G)
      (_ : ∀ (L : SimpleGraph W) [DecidableRel L.Adj], L.Connected → SO6 L ≤ SO6 K),
      Nonempty (G ≃g K) :=
  SixthSombor.unique_maximizer

public theorem problem_minimum :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (_ : G.Connected), 0 ≤ SO6 G ∧ (SO6 G = 0 ↔ ∀ u v : V, G.degree u = G.degree v) :=
  SixthSombor.minimum

public theorem problem_small_order :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (_ : Fintype.card V ≤ 2), SO6 G = 0 :=
  SixthSombor.small_order
