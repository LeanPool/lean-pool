/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxMinDefs

/-! # Restrictions on occurrences at positions of given parity -/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- A label occurs at most once per parity. Every support edge joining
    opposite parities is used somewhere in the walk. -/
structure Regular (c : Caps n) (a : Fin n) (w : List (Fin n)) : Prop where
  /-- No vertex occurs twice at even positions, counting the initial vertex at position zero. -/
  even : (evens (a :: w)).Nodup
  /-- No vertex occurs twice at odd positions in the displayed vertex list. -/
  odd : (odds (a :: w)).Nodup
  /-- The walk uses every supported edge between distinct vertices at opposite parities. -/
  uses : ∀ s ∈ evens (a :: w), ∀ t ∈ odds (a :: w), s ≠ t → 0 < c (edge s t) →
    edge s t ∈ walk a w a

end DegreeBox
