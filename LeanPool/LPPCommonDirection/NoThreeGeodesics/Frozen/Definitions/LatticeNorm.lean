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

/-!
# Lattice norm

`|z|₁`, Section 2.1: the taxicab norm of a signed lattice point.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- `|z|₁`, Section 2.1: the taxicab norm of a signed lattice point. -/
def latticeNorm (z : Lattice) : ℝ :=
  |(z.1 : ℝ)| + |(z.2 : ℝ)|

end LPP.NoThreeGeodesics
