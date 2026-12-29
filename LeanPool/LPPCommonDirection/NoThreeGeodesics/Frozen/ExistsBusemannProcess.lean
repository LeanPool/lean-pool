/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ForwardWeightSigma
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OrderedPassage
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments

import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessInputs

/-! # Exists Busemann process -/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- *Geodesics with a common direction*, Theorem 3.5(a)–(h).

There is one process and one measurable, shift-invariant event of probability one
on which all eight clauses hold. Every face-directed geodesic escapes in both
coordinates, so its field `A_π` is defined there. Sign equality for each fixed
direction is stated separately. -/
theorem exists_busemann_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    let hAbs : HasAbsoluteMomentAbove μ 2 :=
      has_absolute_moment_above_two_of_part_moments μ hneg hpos
    ∃ (P : DirectionIndexedBusemannProcess μ g)
      (left right : Direction → Direction)
      (intoA : P.event ⊆ geodesicBusemannEvent μ hμ hAbs),
      -- `eq:face-ends`: the endpoints used in the continuity clauses.
      (∀ ξ : Direction,
        𝒰[g, ξ] =
          {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
        (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1) ∧
      -- Theorem 3.5(a).
      (∀ ω ∈ P.event, ∀ (ξ : Direction) (plus : Bool),
        isAdditive (busemannBranch P ξ plus ω) ∧
          recoversEnvironment ω (busemannBranch P ξ plus ω) ∧
          ∀ x y z : Lattice,
            busemannBranch P ξ plus ω (x + z) (y + z) =
              busemannBranch P ξ plus (shiftEnvironment z ω) x y) ∧
      -- Theorem 3.5(b), `t.mono`.
      (∀ ω ∈ P.event, ∀ ξ ζ : Direction, ξ.val.1 < ζ.val.1 →
        cocycleSoutheastLE (B⁻[P, ξ] ω) (B⁺[P, ξ] ω) ∧
          cocycleSoutheastLE (B⁺[P, ξ] ω) (B⁻[P, ζ] ω) ∧
          cocycleSoutheastLE (B⁻[P, ζ] ω) (B⁺[P, ζ] ω)) ∧
      -- Theorem 3.5(b), `eq:face-const`.
      (∀ ω ∈ P.event, ∀ ξ ζ : Direction,
        ξ.val.1 < ζ.val.1 → ζ ∈ 𝒰[g, ξ] →
        B⁻[P, ξ] ω = B⁺[P, ξ] ω ∧
          B⁺[P, ξ] ω = B⁻[P, ζ] ω ∧
          B⁻[P, ζ] ω = B⁺[P, ζ] ω) ∧
      (∀ ω ∈ P.event, ∀ ξ : Direction,
        𝒰[g, ξ] ≠ {ξ} → B⁻[P, ξ] ω = B⁺[P, ξ] ω) ∧
      -- Theorem 3.5(c), `eq:bus-cont`: both approaching branches.
      (∀ ω ∈ P.event, ∀ (ξ : Direction) (plus : Bool) (x y : Lattice),
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x y)
          (nhdsWithin (right ξ)
            {ζ : Direction | (right ξ).val.1 < ζ.val.1})
          (𝓝 (B⁺[P, right ξ] ω x y)) ∧
        B⁺[P, right ξ] ω x y = B⁺[P, ξ] ω x y ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x y)
          (nhdsWithin (left ξ)
            {ζ : Direction | ζ.val.1 < (left ξ).val.1})
          (𝓝 (B⁻[P, left ξ] ω x y)) ∧
        B⁻[P, left ξ] ω x y = B⁻[P, ξ] ω x y) ∧
      -- Theorem 3.5(d), `eq:axes`.
      (∀ ω ∈ P.event, ∀ (x : Lattice) (plus : Bool),
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₁))
          (approachDirection (1, 0)) (𝓝 (ω x)) ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₂))
          (approachDirection (1, 0)) atTop ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₂))
          (approachDirection (0, 1)) (𝓝 (ω x)) ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x (x + e₁))
          (approachDirection (0, 1)) atTop) ∧
      -- Theorem 3.5(e): all ordinary nontrivial rays.
      (∀ ω ∈ P.event, ∀ (u : Lattice) (π : ℕ → Lattice),
        π ∈ 𝒢[ω,u] → ¬ IsTrivialRay u π →
        ∃ ξ : Direction, IsFaceDirectedRay g ξ π) ∧
      -- Theorem 3.5(f): every calibrated ray, with unrestricted ties.
      (∀ (ω : WeightEnvironment) (hω : ω ∈ P.event),
        ∀ (ξ : Direction) (plus : Bool) (u : Lattice) (π : ℕ → Lattice),
          IsBusemannGeodesic ω
            (recoveringBusemannBranch P ξ plus ⟨ω, hω⟩) u π →
          IsFaceDirectedRay g ξ π) ∧
      -- Theorem 3.5(g), `eq:Api`, `eq:sandwich`.
      (∀ (ω : WeightEnvironment) (hω : ω ∈ P.event),
        ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
          π ∈ 𝒢[ω,u] → IsFaceDirectedRay g ξ π →
          ∃ hπA : π ∈ geodesicBusemannDomain ω,
            let ωA : GeodesicBusemannEnvironment μ hμ hAbs :=
              ⟨ω, intoA hω⟩
            let πA : GeodesicBusemannRay ω := ⟨π, hπA⟩
            IsGeodesicBusemann ω π A[ωA, πA] ∧
              cocycleSoutheastLE (B⁻[P, ξ] ω) A[ωA, πA] ∧
              cocycleSoutheastLE A[ωA, πA] (B⁺[P, ξ] ω) ∧
              (B⁻[P, ξ] ω = B⁺[P, ξ] ω →
                ∀ plus : Bool,
                  IsBusemannGeodesic ω
                    (recoveringBusemannBranch P ξ plus ⟨ω, hω⟩) u π)) ∧
      -- Theorem 3.5(h), `eq:extremal`.
      (∀ ω ∈ P.event, ∀ (ξ : Direction) (u : Lattice),
        let γminus := selectedCocycleGeodesic (B⁻[P, ξ] ω) false u
        let γplus := selectedCocycleGeodesic (B⁺[P, ξ] ω) true u
        γminus ∈ 𝒢[ω,u] ∧ IsFaceDirectedRay g ξ γminus ∧
          γplus ∈ 𝒢[ω,u] ∧ IsFaceDirectedRay g ξ γplus ∧
          ∀ π : ℕ → Lattice,
            π ∈ 𝒢[ω,u] → IsFaceDirectedRay g ξ π →
            ∀ n : ℕ,
              (γminus n).1 ≤ (π n).1 ∧
                (π n).1 ≤ (γplus n).1) := by
  exact LPP.NoThreeGeodesics.Proof.exists_busemann_process μ hμ hneg hpos g hShape


end LPP.NoThreeGeodesics
