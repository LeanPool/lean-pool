/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Edge

/-!
# Vertical edges.

Frozen statement-surface definition. Source: AH-tex 372-385 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

namespace AhlbergHoffman

/-- The edge `{x, x + (0,1)}`. -/
def vEdge (x : ℤ × ℤ) : Edge := ⟨s(x, x + (0, 1)), by simp [grid]⟩

end AhlbergHoffman
