/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.Direction
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeField
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DifferentiableShape
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionTilt
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SelectedGeodesicFamily
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.IsNontrivialRay
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.IsFaceDirected
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannVersion
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.TiltStrictlyBefore
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SignEqualityEvent
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BusemannMinus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.BusemannPlus
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DiscreteJacobian

/-!
# Marked event

`M_z^{ζ₁,ζ₂,δ}`, equation `eq:mark`: marked environments in `Ω₁'`.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- `M_z^{ζ₁,ζ₂,δ}`, equation `eq:mark`: marked environments in `Ω₁'`.
The rational threshold is an explicit parameter. -/
def markedEvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (z : Lattice) : Set WeightEnvironment :=
  {ω | ω ∈ signEqualityEvent P D ∧
    ∃ π ∈ selectedGeodesicFamily ω,
      IsNontrivialRay π ∧
      ∃ ξ : Direction,
        IsFaceDirected g ξ π ∧
        TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ξ) ∧
        TiltStrictlyBefore (directionTilt g ξ) (directionTilt g ζ₂) ∧
        (δ : ℝ) <
          J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π, B⁺[P, ξ] ω] z}

end LPP.NoThreeGeodesics
