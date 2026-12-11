/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions

/-!
# Differentiable shape

Functions `g` differentiable on the open quadrant, as in Section 3.1 and `eq:face`.
-/

@[expose] public section

open LPPDifferentiability LPPStatements

namespace LPP.NoThreeGeodesics

/-- Functions `g` differentiable on the open quadrant, as in Section 3.1
and `eq:face`. The shape-function property is a separate hypothesis. -/
abbrev DifferentiableShape :=
  {g : Quadrant → ℝ // DifferentiableOnOpenQuadrant g}

end LPP.NoThreeGeodesics
