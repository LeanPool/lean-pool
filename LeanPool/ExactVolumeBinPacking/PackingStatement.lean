/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Packing Statement
-/

@[expose] public section

namespace ExactPacking

/-- A real assignment to a finite set of exactly three times m labelled items. -/
structure Assignment where
  /-- The finite type of distinct item labels. -/
  V : Type
  finite : Fintype V
  decEq : DecidableEq V
  /-- The common reference value for the fractional number of bins and the normalized label count.
  -/
  m : ℕ
  /-- The signed real score used to perturb the size of each label from one third. -/
  a : V → ℝ
  card_eq : @Fintype.card V finite = 3 * m

attribute [instance] Assignment.finite Assignment.decEq

/-- A fractional perfect cover by score-zero triples, with total incident weight one at every label.
-/
def Assignment.Fractional (X : Assignment) : Prop :=
  ∃ weight : Finset X.V → ℝ,
    (∀ T, 0 ≤ weight T) ∧
    (∀ T, 0 < weight T → T.card = 3 ∧ ∑ x ∈ T, X.a x = 0) ∧
    ∀ x : X.V, ∑ T ∈ Finset.univ.filter (fun T => x ∈ T), weight T = 1

/-- A family of pairwise disjoint triples whose score sums are nonpositive. -/
def Assignment.Matching (X : Assignment) (P : Finset (Finset X.V)) : Prop :=
  (∀ T ∈ P, T.card = 3) ∧
  (P : Set (Finset X.V)).PairwiseDisjoint id ∧
  (∀ T ∈ P, ∑ x ∈ T, X.a x ≤ 0)

/-- Conjecture 9.1 of Yuan, Teng and Sun, in its labelled matching formulation. -/
def YuanTengSun91 : Prop :=
  ∀ X : Assignment, 0 < X.m → (∑ x, X.a x) = 0 → X.Fractional →
    ∃ P, X.Matching P ∧ X.m - 2 ≤ P.card

end ExactPacking
