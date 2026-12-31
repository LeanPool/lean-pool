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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DefaultDirection
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.NormalizedCompetitionInterface

/-!
# Competition direction

`ξ_*(y)`, Remark 4.4 and `eq:ci-meas`: the interior limit of the finite interface, with
`defaultDirection` when no interior limit exists.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- `ξ_*(y)`, Remark 4.4 and `eq:ci-meas`: the interior limit of the finite
interface, with `defaultDirection` when no interior limit exists. -/
noncomputable def competitionDirection (ω : WeightEnvironment)
    (y : Lattice) : Direction := by
  classical
  exact if h : ∃ ξ : Direction,
      Tendsto (normalizedCompetitionInterface ω y) atTop
        (𝓝 (quadrantInclusion ξ.val))
    then Classical.choose h
    else defaultDirection

end LPP.NoThreeGeodesics
