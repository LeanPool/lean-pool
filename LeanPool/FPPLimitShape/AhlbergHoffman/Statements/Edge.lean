/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid

/-!
# The edges of `ℤ²`.

Frozen statement-surface definition. Source: AH-tex 246 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

namespace AhlbergHoffman

/-- The nearest-neighbour edges of `ℤ²` (AH's `E²`). -/
@[reducible] def Edge : Type := grid.edgeSet

end AhlbergHoffman
