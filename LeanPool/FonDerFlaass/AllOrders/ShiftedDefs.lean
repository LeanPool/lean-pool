/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Shifted Defs -/

@[expose] public section

open Finset Fdf

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
/-- A zero-score core with a positive sum of the two excesses. -/
def WeakCore (G : V → V → Prop) (S : Finset V) (t : ℤ) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    t ≤ (A.card : ℤ) ∧ t ≤ (B.card : ℤ) ∧ 1 ≤ (A.card : ℤ) + B.card - 2 * t ∧
    score G A B t = 0

open scoped Classical in
/-- Each exterior vertex has a class of equal shadow neighborhoods
large enough to leave at most t other exterior vertices. -/
def ExteriorTwins (G : V → V → Prop) (C : Finset V) (t : ℤ) : Prop :=
  ∀ z ∈ C, ∃ U ⊆ C, (C.card : ℤ) - t ≤ (U.card : ℤ) ∧
    ∀ w ∈ U, ∀ v, adj G w v ↔ adj G z v

end FonDerFlaassV2
