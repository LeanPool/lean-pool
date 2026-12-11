/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ForwardWeightSigma
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OrderedPassage
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GFace

/-!
# Is face directed ray

A ray directed into `𝒰_ξ`, as in Theorem 3.5(e)–(h).
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- A ray directed into `𝒰_ξ`, as in Theorem 3.5(e)–(h).
The normalization uses the number of steps from the starting vertex. -/
def IsFaceDirectedRay (g : DifferentiableShape) (ξ : Direction)
    (π : ℕ → Lattice) : Prop :=
  GeodesicGeometry.IsDirectedInto π (Subtype.val '' 𝒰[g, ξ])

end LPP.NoThreeGeodesics
