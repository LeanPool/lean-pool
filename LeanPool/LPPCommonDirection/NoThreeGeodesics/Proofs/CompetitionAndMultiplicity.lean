/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionThreshold
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.JumpDirectionNoTies
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInitialSplit
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInterfaceLimit
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionExceptionalDirections
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInterfaceProperties
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ContinuityDirectionTies
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ContinuityDirectionMultiplicity

/-!
# Competition directions and geodesic multiplicity

These results give the competition direction and its geodesic characterization from Remark 4.4.
They also collect the no-tie and continuity-direction multiplicity statements of Lemma 7.3 and
Proposition 7.4 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/--
Remark 4.4: the competition direction, its split characterization, and exceptional directions.
-/
theorem Proof.competition_interface_direction_properties
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∀ᵐ ω ∂weightLaw μ,
      (∀ y : Lattice,
        Tendsto (normalizedCompetitionInterface ω y) atTop
          (𝓝 (quadrantInclusion (competitionDirection ω y).val)) ∧
        𝒰[g, competitionDirection ω y] = {competitionDirection ω y} ∧
        ∀ ξ : Direction, HasInitialSplit ω g ξ y ↔ ξ = competitionDirection ω y) ∧
      (∀ u : Lattice,
        (multipleGeodesicDirections ω g u).Countable ∧
        (multipleGeodesicDirections ω g u).Infinite ∧
        multipleGeodesicDirections ω g u ⊆
          competitionDirection ω '' {z : Lattice | u ≤ z}) := by
  exact competition_interface_properties μ hμ hneg hpos g hShape

/--
Proposition 7.4: continuity directions have one tie level and at most two face-directed
geodesics from each root.
-/
theorem Proof.continuity_direction_multiplicity
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∀ᵐ ω ∂weightLaw μ, ∀ ξ : Direction,
      ξ ∉ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω) →
      (∀ x y : Lattice,
        HasTie (B⁻[P, ξ] ω) x → HasTie (B⁻[P, ξ] ω) y →
        antidiagonalLevel x = antidiagonalLevel y) ∧
      (∀ u : Lattice, HasAtMostTwo (faceDirectedGeodesics ω g ξ u)) := by
  exact continuity_direction_ties_and_multiplicity μ hμ hneg hpos g hShape P

/-- Lemma 7.3: both branches are tie-free at every jump direction. -/
theorem Proof.jump_directions_have_no_ties
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∀ᵐ ω ∂weightLaw μ,
      ∀ ξ ∈ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω),
        ∀ (plus : Bool) (x : Lattice), ¬HasTie (branchField P ξ plus ω) x := by
  exact no_ties_at_jump_directions μ hμ hneg hpos g hShape P

end LPP.NoThreeGeodesics
