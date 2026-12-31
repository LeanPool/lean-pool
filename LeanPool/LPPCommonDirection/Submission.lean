/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LPPCommonDirection.Differentiability.Statements
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.AllDirectedGeodesicsAreBusemann
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.AtMostTwoGeodesicsInEachDirection
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.ExistsBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.ExistsMultiplicityEvent
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann LPP.NoThreeGeodesics
open scoped LPP.NoThreeGeodesics

public theorem problem_all_directed_geodesics_are_busemann :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (_ : NotAPointMass μ)
    (_ : HasNegativePartMomentAbove μ 2)
    (_ : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (_ : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g),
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
                (busemannCocycle P ⟨ω, h₂ hω⟩ ξ true) u π :=
  LPP.NoThreeGeodesics.all_directed_geodesics_are_busemann

public theorem problem_exists_multiplicity_event :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (_ : NotAPointMass μ)
    (_ : HasNegativePartMomentAbove μ 2)
    (_ : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (_ : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (E₂ : Set WeightEnvironment)
    (_ : MeasurableSet E₂)
    (_ : weightLaw μ E₂ = 1)
    (_ : ∀ (z : Lattice) (ω : WeightEnvironment),
      shiftEnvironment z ω ∈ E₂ ↔ ω ∈ E₂),
    Nonempty (MultiplicityEvent P E₂) :=
  LPP.NoThreeGeodesics.exists_multiplicity_event

public theorem problem_at_most_two_geodesics_in_each_direction :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (_ : NotAPointMass μ)
    (_ : HasNegativePartMomentAbove μ 2)
    (_ : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (_ : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (E₂ : Set WeightEnvironment) (E₃ : MultiplicityEvent P E₂)
    (ω : WeightEnvironment) (_ : ω ∈ E₃.event),
    ∀ (u : Lattice) (ξ : ClosedDirection),
      HasAtMostTwo (directionDirectedGeodesics ω ξ u) :=
  LPP.NoThreeGeodesics.at_most_two_geodesics_in_each_direction
