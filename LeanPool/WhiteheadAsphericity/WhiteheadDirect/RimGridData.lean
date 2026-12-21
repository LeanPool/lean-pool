/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PeriodArcs

/-!
# Cyclic subdivision of the square boundary

The closed arcs cover the rim. Only adjacent arcs intersect, at the
specified common endpoint, and the two neighbours of a vertex differ.
-/

@[expose] public section

open scoped unitInterval
namespace WhiteheadDirect

/-- A cyclic subdivision of the rim with compatible parametrizations of the arcs. -/
structure RimGrid (n : ℕ) where
  /-- The cyclic successor of a rim segment. -/
  next : Equiv.Perm (Fin n)
  apart : ∀ i, next i ≠ i
  apart2 : ∀ i, next (next i) ≠ i
  /-- The parametrization of the corresponding rim arc. -/
  arc : Fin n → C(I, Period.S)
  joins : ∀ i, arc i 1 = arc (next i) 0
  onto : ∀ x, ∃ i t, arc i t = x
  unique : ∀ i j s t, arc i s = arc j t →
    (i = j ∧ s = t) ∨ (next i = j ∧ s = 1 ∧ t = 0) ∨ (next j = i ∧ t = 1 ∧ s = 0)

end WhiteheadDirect
