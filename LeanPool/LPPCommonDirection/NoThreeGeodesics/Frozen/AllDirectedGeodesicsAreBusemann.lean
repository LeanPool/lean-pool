/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.BusemannCalibrationTheorems

/-! # All directed geodesics are Busemann -/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- *Geodesics with a common direction*, Theorem 4.1.

On one shift-invariant event of probability one, every face-directed geodesic
follows either the minus or the plus branch of the given process along its entire ray.
This holds simultaneously over all directions, including random jump directions. -/
theorem all_directed_geodesics_are_busemann
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ Ω₂ : Set WeightEnvironment, ∃ h₂ : Ω₂ ⊆ P.event,
      MeasurableSet Ω₂ ∧ weightLaw μ Ω₂ = 1 ∧
      (∀ (z : Lattice) (ω : WeightEnvironment),
        shiftEnvironment z ω ∈ Ω₂ ↔ ω ∈ Ω₂) ∧
      ∀ (ω : WeightEnvironment) (hω : ω ∈ Ω₂),
        ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
          π ∈ 𝒢[ω,u] → IsFaceDirected g ξ π →
            IsBusemannGeodesic ω
                (busemannCocycle P ⟨ω, h₂ hω⟩ ξ false) u π ∨
              IsBusemannGeodesic ω
                (busemannCocycle P ⟨ω, h₂ hω⟩ ξ true) u π := by
  exact LPP.NoThreeGeodesics.Proof.all_directed_geodesics_are_busemann μ hμ hneg hpos g hShape P


end LPP.NoThreeGeodesics
