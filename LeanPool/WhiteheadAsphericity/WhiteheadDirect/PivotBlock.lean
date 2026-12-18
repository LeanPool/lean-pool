/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotTurn

/-!
# Positions in the word of a pivot move

Multiplication reads paths in reverse order. Thus an old position
contributes its retained letter followed in the product by the
connecting edge for the turn immediately before that position.
Either contribution may be absent.
-/

@[expose] public section

namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

/-- The occurrence positions that cross the chosen cut. -/
abbrev turnPos := {p : Fin m.positions // m.crosses H p}

/-- The old positions that survive and the new positions contributed by cut crossings. -/
abbrev pivotPos :=
  {p : Fin m.positions // m.X.letter (m.W.start p) ≠ m.X.letter i} ⊕ m.turnPos H

/-- Replace an occurrence by its surviving original letter and its new crossing letter when
applicable. -/
def pivotBlock (p : Fin m.positions) : List (m.pivotPos i H) :=
  (if h : m.X.letter (m.W.start p) ≠ m.X.letter i then [.inl ⟨p, h⟩] else []) ++
    (if h : m.crosses H p then [.inr ⟨p, h⟩] else [])

/-- Read the generator and orientation of a position after the pivot. -/
def pivotStart : m.pivotPos i H → Fin m.letters × Bool
  | .inl p => m.X.direction (m.W.start p.val)
  | .inr p => m.X.direction (if m.W.start p.val ∈ H then i else m.X.opp i)

end WhiteheadDirect.Model
