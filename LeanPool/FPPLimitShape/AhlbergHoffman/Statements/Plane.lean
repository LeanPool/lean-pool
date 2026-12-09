/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The plane.

Frozen statement-surface definition. Source: AH-tex 251, 332-334 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

namespace AhlbergHoffman

/-- The plane `ℝ²` with the Euclidean norm. -/
@[reducible] def Plane : Type := EuclideanSpace ℝ (Fin 2)

end AhlbergHoffman
