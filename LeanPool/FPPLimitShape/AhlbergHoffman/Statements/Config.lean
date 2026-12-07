/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Basic.NNReal.Defs
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Edge

/-!
# Weight configurations.

Frozen statement-surface definition. Source: AH-tex 246 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman

/-- Weight configurations `ω ∈ Ω₁ = [0,∞)^{E²}`. -/
@[reducible] def Config : Type := Edge → ℝ≥0

end AhlbergHoffman
