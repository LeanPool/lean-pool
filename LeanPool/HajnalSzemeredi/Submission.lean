/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HajnalSzemeredi.Final
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hajnalSzemeredi.{u_1} :
    ∀ {V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
      (∀ (v : V), G.degree v ≤ r) →
        ∃ (C : G.Coloring (Fin (r + 1))),
          ∀ (i j : Fin (r + 1)),
            Finset.card.{u_1} (α := V) {v : V | (C : V → Fin (r + 1)) v = i} ≤
              Finset.card.{u_1} (α := V) {v : V | (C : V → Fin (r + 1)) v = j} + 1 :=
  _root_.HajnalSzemeredi.hajnalSzemeredi

public theorem problem_hajnalSzemeredi_exact.{u_1} :
    ∀ {V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (r s : ℕ),
      Fintype.card V = s * (r + 1) →
        (∀ (v : V), G.degree v ≤ r) →
          ∃ (C : G.Coloring (Fin (r + 1))),
            ∀ (i : Fin (r + 1)),
              Finset.card.{u_1} (α := V) {v : V | (C : V → Fin (r + 1)) v = i} = s :=
  _root_.HajnalSzemeredi.hajnalSzemeredi_exact
