/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.InvariantMultiplicityEvent
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.Busemann.Probability.AtomlessFutureLevelNoTies
import Mathlib.Tactic

/-! # Exists multiplicity event -/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- *Geodesics with a common direction*, Theorem 4.2.

There is one shift-invariant event of probability one carrying all four conclusions.
It can be chosen inside any prescribed shift-invariant event of probability one,
in particular inside the event `Ω₂` of Theorem 4.1. -/
theorem exists_multiplicity_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (E₂ : Set WeightEnvironment)
    (hE₂meas : MeasurableSet E₂)
    (hE₂full : weightLaw μ E₂ = 1)
    (hE₂inv : ∀ (z : Lattice) (ω : WeightEnvironment),
      shiftEnvironment z ω ∈ E₂ ↔ ω ∈ E₂) :
    Nonempty (MultiplicityEvent P E₂) := by
  exact LPP.NoThreeGeodesics.Proof.exists_multiplicity_event μ hμ hneg hpos g hShape P E₂ hE₂meas
    hE₂full hE₂inv


end LPP.NoThreeGeodesics
