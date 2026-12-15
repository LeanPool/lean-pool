/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Zarankiewicz.Culik
public import LeanPool.Zarankiewicz.Design
public import LeanPool.Zarankiewicz.Equality
public import LeanPool.Zarankiewicz.Graph
public import LeanPool.Zarankiewicz.Incidence
public import LeanPool.Zarankiewicz.ProjectivePlane
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_roman.{u_1, u_2} :
    ∀ {V : Type u_1} {I : Type u_2} [Fintype I] [DecidableEq V]
      [Fintype V] (B : I → Finset V) (k r l : ℕ),
      (∀ (A : Finset V),
          A.card = r + 1 → Finset.card.{u_2} (α := I) {i : I | A ⊆ B i} ≤ l) →
        (∑ i : I, (B i).card) * k.choose r + Fintype.card I * k.choose (r + 1) ≤
          (Fintype.card V).choose (r + 1) * l + Fintype.card I * (k * k.choose r) :=
  _root_.Zarankiewicz.roman

public theorem problem_roman_eq_iff.{u_1, u_2} :
    ∀ {V : Type u_1} {I : Type u_2} [Fintype I] [DecidableEq V]
      [Fintype V] (B : I → Finset V) (k r l : ℕ),
      0 < r →
        r ≤ k →
          (∀ (A : Finset V),
              A.card = r + 1 → Finset.card.{u_2} (α := I) {i : I | A ⊆ B i} ≤ l) →
            ((∑ i : I, (B i).card) * k.choose r + Fintype.card I * k.choose (r + 1) =
                (Fintype.card V).choose (r + 1) * l + Fintype.card I * (k * k.choose r) ↔
              (∀ (i : I), (B i).card = k ∨ (B i).card = k + 1) ∧
                ∀ (A : Finset V),
                  A.card = r + 1 → Finset.card.{u_2} (α := I) {i : I | A ⊆ B i} = l) :=
  _root_.Zarankiewicz.roman_eq_iff

public theorem problem_zarankiewicz_roman :
    ∀ (m n k r l : ℕ),
      SimpleGraph.zarankiewicz m n (r + 1) (l + 1) * k.choose r + n * k.choose (r + 1) ≤
        m.choose (r + 1) * l + n * (k * k.choose r) :=
  _root_.SimpleGraph.zarankiewicz_roman

public theorem problem_isGreatest_culik :
    ∀ (m n r l : ℕ),
      r ≤ m →
        m.choose (r + 1) * l ≤ n →
          IsGreatest
            {e : ℕ |
              ∃ (B : Fin n → Finset (Fin m)),
                (∀ (A : Finset (Fin m)),
                    A.card = r + 1 → Finset.card (α := Fin n) {i : Fin n | A ⊆ B i} ≤ l) ∧
                  ∑ i : Fin n, (B i).card = e}
            (n * r + m.choose (r + 1) * l) :=
  _root_.Zarankiewicz.isGreatest_culik

public theorem problem_isGreatest_rectangleFree.{u_1, u_2} :
    ∀ (P : Type u_1) (L : Type u_2) [Membership P L]
      [Configuration.ProjectivePlane P L] [Finite P] [Fintype L],
      IsGreatest
        {e : ℕ |
          ∃ (B : L → Finset P),
            (¬∃ (A : Finset P) (T : Finset L), A.card = 2 ∧ T.card = 2 ∧ ∀ i ∈ T, A ⊆ B i) ∧
              ∑ i : L, (B i).card = e}
        ((Configuration.ProjectivePlane.order P L ^ 2 +
              Configuration.ProjectivePlane.order P L +
            1) *
          (Configuration.ProjectivePlane.order P L + 1)) :=
  _root_.Configuration.ProjectivePlane.isGreatest_rectangleFree

public theorem problem_replication_eq_div.{u_1, u_2} :
    ∀ {V : Type u_1} {I : Type u_2} {d : IncidenceSystem V I}
      [Finite.{u_1 + 1} (↑d.carrier : Type u_1)] [Finite.{u_2 + 1} (↑d.blockSet : Type u_2)]
      {k t l : ℕ},
      d.IsUniform k →
        (∀ S ⊆ d.carrier,
            S.ncard = t →
              Set.ncard.{u_2} (α := I) {i : I | i ∈ d.blockSet ∧ S ⊆ d.block i} = l) →
          ∀ A ⊆ d.carrier,
            A.ncard ≤ t →
              t ≤ k →
                Set.ncard.{u_2} (α := I) {i : I | i ∈ d.blockSet ∧ A ⊆ d.block i} =
                  (d.carrier.ncard - A.ncard).choose (t - A.ncard) * l /
                    (k - A.ncard).choose (t - A.ncard) :=
  _root_.IncidenceSystem.IsUniform.replication_eq_div
