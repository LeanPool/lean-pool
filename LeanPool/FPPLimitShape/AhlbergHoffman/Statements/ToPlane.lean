/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

import Mathlib.Combinatorics.SimpleGraph.Init
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Plane

/-!
# Lattice points in the plane.

Frozen statement-surface definition. Source: AH-tex 251 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- A lattice point as a point of the plane. -/
noncomputable def toPlane (z : ℤ × ℤ) : Plane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

end AhlbergHoffman
