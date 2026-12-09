/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EvenGraphCycles
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_cycleDecomp.{u_1} :
    ∀ {V : Type u_1} [DecidableEq V] {E : Finset (Sym2 V)},
      (∀ e ∈ E, ¬e.IsDiag) →
        (∀ (v : V), Even (E.cycleEdgeDegree v)) →
          ∃ (cs : List (List V)),
            (∀ c ∈ cs, c.Nodup ∧ 3 ≤ c.length) ∧
              (List.flatMap List.cycleEdges cs).Nodup ∧
                (List.flatMap List.cycleEdges cs).toFinset = E :=
  _root_.Finset.exists_cycleDecomp

public theorem problem_exists_edge_pairing_of_even.{u_1} :
    ∀ {V : Type u_1} [DecidableEq V] {E : Finset (Sym2 V)},
      (∀ (v : V), Even (E.cycleEdgeDegree v)) →
        ∃ (pair : V → Sym2 V → Sym2 V),
          ∀ (v : V),
            ∀ e ∈ E, v ∈ e → pair v e ∈ E ∧ v ∈ pair v e ∧ pair v e ≠ e ∧ pair v (pair v e) = e :=
  _root_.Finset.exists_edge_pairing_of_even
