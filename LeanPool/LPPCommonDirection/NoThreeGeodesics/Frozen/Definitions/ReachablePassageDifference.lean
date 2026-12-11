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
# Reachable passage difference

Finite-target differences for `eq:buslim` and `eq:Api`.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- Finite-target differences for `eq:buslim` and `eq:Api`.
The value is `L_{x,v} - L_{y,v}` when `v` is reachable from both `x` and `y`,
and zero otherwise. -/
noncomputable def reachablePassageDifference
    (ω : WeightEnvironment) (x y v : Lattice) : ℝ := by
  classical
  exact if h : x ≤ v ∧ y ≤ v then
    orderedPassage ω ⟨(x, v), h.1⟩ -
      orderedPassage ω ⟨(y, v), h.2⟩
  else 0

end LPP.NoThreeGeodesics
