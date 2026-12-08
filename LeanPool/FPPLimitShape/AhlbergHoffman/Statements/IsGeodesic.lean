/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PassageTime

/-!
# Finite geodesics.

Frozen statement-surface definition. Source: AH-tex 250 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman

/-- A finite geodesic: a walk attaining the passage time. -/
def IsGeodesic (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : Prop :=
  walkCost ω p = passageTime ω u v

end AhlbergHoffman
