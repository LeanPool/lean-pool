/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RomanDominationGap.Bounds
meta import LeanPoolLinters.Challenge

/-! # The first gap in Chen’s Roman domination bound -/

challenge_pair

open Roman Finset

public theorem chen_gap :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), ¬ separated G →
      romanNumber G + romanNumber (delta G) + 2 ≤ limit G :=
  Roman.chen_gap

public theorem chen_one_below :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      romanNumber G + romanNumber (delta G) + 1 = limit G ↔ secondLevel G :=
  Roman.chen_one_below

public theorem partition_equality :
    ∀ {V : Type*} {G H : SimpleGraph V} {B : ℕ → Finset V} (I : Finset ℕ),
      (∀ i, Opp G H (B i)) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, (G.Adj x y ↔ H.Adj x y)) →
      (score G H (partitionVertices B I) = budget B I ↔
        (∀ i ∈ I, Shape G H (B i)) ∧ Quiet G B I ∧ Thin G (singles B I)) :=
  Roman.partition_equality

public theorem degree_matching :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset (Finset ℕ)),
      (∀ p ∈ M, CrossPair G p) →
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q) →
      romanNumber G + romanNumber (delta G) + M.card ≤ limit G ∧
      romanNumber G + romanNumber (delta G) + 2 * (largeDegreePairs G M).card ≤ limit G ∧
      romanNumber G + romanNumber (delta G) + 2 * (M \ largeDegreePairs G M).card ≤ limit G + 1 :=
  Roman.degree_matching
