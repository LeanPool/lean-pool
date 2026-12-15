/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ShapeGradient

/-!
# Direction tilt

`h_ξ = -∇g(ξ)`, equation `eq:face`: coordinates of the direction's tilt.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `h_ξ = -∇g(ξ)`, equation `eq:face`: coordinates of the direction's tilt. -/
noncomputable def directionTilt (g : DifferentiableShape) (ξ : Direction) : ℝ × ℝ :=
  (-(shapeGradient g ξ) (1, 0), -(shapeGradient g ξ) (0, 1))

end LPP.NoThreeGeodesics
