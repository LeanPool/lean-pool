/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.TwoExtremalGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MultiplicityEvent
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.BusemannCalibrationTheorems
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionAndMultiplicity
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.OrdinaryRayExtrema

/-!
# One event for geodesic multiplicity

One shift-invariant event of full probability carries the conclusions about jump directions,
continuity directions, face multiplicity, and all geodesics. It combines the calibration and tie
results. This supports Theorem 4.2 of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- *Geodesics with a common direction*, Theorem 4.2.

One invariant event of full probability carries a unique geodesic from each root for each
branch at jump directions, a single tie level at continuity directions, at most two geodesics
per face, and a description of all semi-infinite geodesics. -/
theorem Proof.exists_multiplicity_event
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
  exact exists_invariant_multiplicity_event μ hμ hneg hpos g hShape P E₂
    hE₂meas hE₂full hE₂inv

end LPP.NoThreeGeodesics
