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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ReachablePassageDifference
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionalTarget

/-! # Forward Busemann version -/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- An explicit version for the forward-measurability assertion of
Theorem 3.4: the unique finite limit of deterministic-target differences,
with value zero when no unique finite limit exists. -/
noncomputable def forwardBusemannVersion
    (u : Lattice) (ξ : Direction) (x y : Lattice)
    (ω : WeightEnvironment) : ℝ := by
  classical
  exact if h : ∃! b : ℝ,
      Tendsto
        (fun n => reachablePassageDifference ω x y (directionalTarget u ξ n))
        atTop (𝓝 b) then
    Classical.choose h.exists
  else 0

end LPP.NoThreeGeodesics
