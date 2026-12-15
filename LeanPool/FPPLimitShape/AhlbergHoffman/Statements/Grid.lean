/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The nearest-neighbour graph of `ℤ²`.

Frozen statement-surface definition. Source: AH-tex 246-250 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

namespace AhlbergHoffman

/-- The nearest-neighbour graph of `ℤ²`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun x y => y = x + (1, 0) ∨ y = x + (0, 1)

end AhlbergHoffman
