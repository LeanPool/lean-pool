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
# G face

`𝒰_ξ`, equation `eq:face`: interior directions with the same gradient as `ξ`.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `𝒰_ξ`, equation `eq:face`: interior directions with the same gradient as `ξ`. -/
noncomputable def gFace (g : DifferentiableShape) (ξ : Direction) : Set Direction :=
  {ζ | shapeGradient g ζ = shapeGradient g ξ}

/-- Notation for the support face of a differentiable shape at a direction. -/
scoped notation "𝒰[" g "," ξ "]" => gFace g ξ

end LPP.NoThreeGeodesics
