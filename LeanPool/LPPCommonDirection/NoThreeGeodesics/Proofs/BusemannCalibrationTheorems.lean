/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventExpectation
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventNull
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.NoJacobianCharge
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessInputs
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.AllDirectedGeodesics

/-!
# Busemann calibration of all directed geodesics

The marked-event argument gives a common event of vanishing Jacobians, as in Proposition 6.3. On
an invariant event of probability one, every face-directed geodesic is calibrated by one
Busemann branch for its entire length, proving Theorem 4.1 of *Geodesics with a common direction
in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- Proposition 6.3: expectation and subdivision make every marked event null. -/
theorem Proof.marked_event_null
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    {hμ : NotAPointMass μ} {hmoment : HasAbsoluteMomentAbove μ 2}
    (Q : GeodesicBusemannProcess μ g hμ hmoment)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (hShape : IsShapeFunction μ g.val)
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (horder : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂))
    (δ : ℚ) (hδ : 0 < δ) (z : Lattice) :
    weightLaw μ
      (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z) = 0 := by
  exact marked_event_probability_zero Q hneg hpos hShape D hDcount hDdense
    ζ₁ ζ₂ hζ₁ hζ₂ horder δ hδ z

/--
Proposition 6.3: the Jacobian vanishes on one full event for all selected rays, their face
directions, and lattice sites.
-/
theorem Proof.no_jacobian_charge
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ signEqualityEvent P D ∧
      E ⊆ geodesicBusemannEvent μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos) ∧
      ∀ ω ∈ E, ∀ π ∈ selectedGeodesicFamily ω,
        IsNontrivialRay π →
        ∀ ξ : Direction, IsFaceDirected g ξ π →
          ∀ z : Lattice,
            J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π, B⁺[P, ξ] ω] z = 0 := by
  exact exists_no_jacobian_charge_event μ hμ hneg hpos g hShape P D hDcount hDdense

/--
Theorem 4.1: on one invariant full event, every face-directed ray is calibrated by one given
branch for its whole length.
-/
theorem Proof.all_directed_geodesics_are_busemann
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
  exact exists_invariant_busemann_geodesic_event μ hμ hneg hpos g hShape P

end LPP.NoThreeGeodesics
