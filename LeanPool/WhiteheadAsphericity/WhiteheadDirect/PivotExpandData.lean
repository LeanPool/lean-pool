/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotBlock

/-!
# Data of the expanded graph of a pivot cut

Each vertex becomes a pair of vertices joined by an oriented edge
from the complementary side to the chosen side. The original edges
are still present. A turn crossing the cut traverses a joining edge.
-/

@[expose] public section

namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (H : Finset (Fin m.dirs))

/-- The original positions together with a new position for every crossing. -/
abbrev expandPos := Fin m.positions ⊕ m.turnPos H

/-- Insert a crossing position immediately after the corresponding old position. -/
def expandBlock (p : Fin m.positions) : List (m.expandPos H) :=
  [.inl p] ++ if h : m.crosses H p then [.inr ⟨p, h⟩] else []

/-- Choose the expanded vertex at the end of an old or connecting edge flag. -/
def expandVertex : (Fin m.edges ⊕ Fin m.vertices) × Bool → Fin m.vertices × Bool
  | (.inl e, b) => (m.X.vertex (e, b), decide (m.X.label (e, b) ∈ H))
  | (.inr v, b) => (v, !b)

/-- Read the expanded generator label and orientation of an edge flag. -/
def expandLabel : (Fin m.edges ⊕ Fin m.vertices) × Bool → (Fin m.letters ⊕ Unit) × Bool
  | (.inl e, b) => (.inl (m.X.letter (m.X.label (e, b))), (m.X.direction (m.X.label (e, b))).2)
  | (.inr _, b) => (.inr (), b)

/-- Read the first oriented generator assigned to an expanded occurrence. -/
def expandStart : m.expandPos H → (Fin m.letters ⊕ Unit) × Bool
  | .inl p => (.inl (m.X.letter (m.W.start p)), (m.X.direction (m.W.start p)).2)
  | .inr p => (.inr (), decide (m.W.start p.val ∈ H))

/-- Select the expanded flag followed by the occurrence at the specified level. -/
def expandEnds : m.expandPos H → ℕ → (Fin m.edges ⊕ Fin m.vertices) × Bool
  | .inl p, t => (.inl (m.disks.endAt p t).1, (m.disks.endAt p t).2)
  | .inr p, t => (.inr (m.X.vertex (m.disks.endAt p.val t)), decide (m.W.start p.val ∈ H))

/-- Recover the original face type containing an expanded occurrence. -/
def expandOwner : m.expandPos H → Fin m.faces
  | .inl p => m.X.owner p
  | .inr p => m.X.owner p.val

end WhiteheadDirect.Model
