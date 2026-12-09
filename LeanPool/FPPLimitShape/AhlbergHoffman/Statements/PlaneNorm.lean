/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

import Mathlib.Combinatorics.SimpleGraph.Init
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Plane

/-!
# Norms on the plane.

Frozen statement-surface definition. Source: AH-tex 332-334, 443-460 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- The norms on `ℝ²`. -/
@[reducible] def PlaneNorm : Type := {μ : Seminorm ℝ Plane // ∀ x, μ x = 0 → x = 0}

end AhlbergHoffman
