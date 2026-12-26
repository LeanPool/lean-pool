/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.Quadrant
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape

/-!
# Shape gradient

`∇g(ξ)`, equation `eq:face`: the ambient differential representing the gradient.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `∇g(ξ)`, equation `eq:face`: the ambient differential representing the gradient. -/
noncomputable def shapeGradient (g : DifferentiableShape) (ξ : Direction) :=
  fderiv ℝ (quadrantExtension g.val) (quadrantInclusion ξ.val)

end LPP.NoThreeGeodesics
