/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.Busemann.Probability.AtomlessFutureLevelNoTies
import Mathlib.Tactic

import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionalMultiplicity

/-! # At most two geodesics in each direction -/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- *Geodesics with a common direction*, Corollary 4.3.

On the event `Ω₃` of Theorem 4.2, every starting vertex has at most two
geodesics in each direction of the closed unit segment, including the axes.
The multiplicity event carries the hypotheses needed for this bound. -/
theorem at_most_two_geodesics_in_each_direction
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [_atomless : NullSingletonClass μ]
    (_hμ : NotAPointMass μ)
    (_hneg : HasNegativePartMomentAbove μ 2)
    (_hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (_hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (E₂ : Set WeightEnvironment) (E₃ : MultiplicityEvent P E₂)
    (ω : WeightEnvironment) (hω : ω ∈ E₃.event) :
    ∀ (u : Lattice) (ξ : ClosedDirection),
      HasAtMostTwo (directionDirectedGeodesics ω ξ u) := by
  exact LPP.NoThreeGeodesics.Proof.at_most_two_geodesics_in_each_direction μ g
    P E₂ E₃ ω hω


end LPP.NoThreeGeodesics
