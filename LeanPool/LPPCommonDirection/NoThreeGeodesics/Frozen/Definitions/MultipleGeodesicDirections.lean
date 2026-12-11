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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.FaceDirectedGeodesics

/-!
# Multiple geodesic directions

Directions with at least two face-directed geodesics from `u`, Remark 4.4(3).
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- Directions with at least two face-directed geodesics from `u`,
Remark 4.4(3). -/
def multipleGeodesicDirections (ω : WeightEnvironment)
    (g : DifferentiableShape) (u : Lattice) : Set Direction :=
  {ξ | ∃ π ∈ faceDirectedGeodesics ω g ξ u,
    ∃ ρ ∈ faceDirectedGeodesics ω g ξ u, π ≠ ρ}

end LPP.NoThreeGeodesics
