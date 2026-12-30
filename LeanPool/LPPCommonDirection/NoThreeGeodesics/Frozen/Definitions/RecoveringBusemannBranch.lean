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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.RecoveringCocycle
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BusemannBranch

/-!
# Recovering Busemann branch

`B^{ξσ}(ω)` as a recovering cocycle on `Ω₁`, Theorem 3.5(a).
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- `B^{ξσ}(ω)` as a recovering cocycle on `Ω₁`, Theorem 3.5(a).
Additivity and recovery follow from the properties of the process on this event. -/
def recoveringBusemannBranch {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : DifferentiableShape} (P : DirectionIndexedBusemannProcess μ g)
    (ξ : Direction) (plus : Bool)
    (ω : {ω : WeightEnvironment // ω ∈ P.event}) : RecoveringCocycle ω.val :=
  ⟨busemannBranch P ξ plus ω.val, by
    have h := P.cocycles_on_event ω.val ω.property ξ
    cases plus with
    | false => exact ⟨h.1, h.2.1⟩
    | true => exact h.2.2⟩

end LPP.NoThreeGeodesics
