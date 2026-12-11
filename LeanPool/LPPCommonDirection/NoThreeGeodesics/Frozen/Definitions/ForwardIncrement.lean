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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.PassageTo
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DeterministicTarget
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LimitOrZero

/-!
# Forward increment

Forward version of `B^ξ(a,b)`, `eq:buslim`, obtained from deterministic targets.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- Forward version of `B^ξ(a,b)`, `eq:buslim`, obtained from deterministic
targets. Unreachable finite targets and failed limits have fixed zero defaults. -/
noncomputable def forwardIncrement (ξ : Direction) (a b : Lattice)
    (ω : WeightEnvironment) : ℝ :=
  limitOrZero (fun n =>
    passageTo ω a (deterministicTarget ξ n) -
      passageTo ω b (deterministicTarget ξ n))

end LPP.NoThreeGeodesics
