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
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ClosedDirection
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionCoordinate
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DenseCorrection
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.FaceLeftCoordinate
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.FaceRightCoordinate
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BoundedInfOrZero
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BoundedSupOrZero

/-! # Forward correction -/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- `D^{θ±}`, equation `eq:Dpm`, extended by zero at the axes and whenever
the displayed one-sided envelope is not finite. `true` selects the plus sign. -/
noncomputable def forwardCorrection (D : Set Direction) (g : DifferentiableShape)
    (x : Lattice) (θ : ClosedDirection) (plus : Bool)
    (ω : WeightEnvironment) : ℝ := by
  classical
  exact if h : 0 < θ.val.1 ∧ 0 < θ.val.2 then
    let ξ : Direction := ⟨θ.val, ⟨h.1, h.2, θ.property⟩⟩
    if plus then
      boundedInfOrZero
        {r | ∃ ζ ∈ D,
          faceRightCoordinate g ξ < directionCoordinate ζ ∧
            r = denseCorrection x ζ ω}
    else
      boundedSupOrZero
        {r | ∃ ζ ∈ D,
          directionCoordinate ζ < faceLeftCoordinate g ξ ∧
            r = denseCorrection x ζ ω}
  else 0

end LPP.NoThreeGeodesics
