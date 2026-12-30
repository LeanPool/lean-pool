/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.Busemann.Probability.AtomlessFutureLevelNoTies
import Mathlib.Tactic
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ClosedDirection
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.NormalizedRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SemiInfiniteGeodesics

/-!
# Direction directed geodesics

The `ξ`-directed members of `𝒢_u`, Section 2.1 and Corollary 4.3.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- The `ξ`-directed members of `𝒢_u`, Section 2.1 and Corollary 4.3. -/
def directionDirectedGeodesics (ω : WeightEnvironment) (ξ : ClosedDirection)
    (u : Lattice) : Set (ℕ → Lattice) :=
  {π | π ∈ 𝒢[ω,u] ∧
    Tendsto (normalizedRay π) atTop (𝓝 (quadrantInclusion ξ.val))}

end LPP.NoThreeGeodesics
