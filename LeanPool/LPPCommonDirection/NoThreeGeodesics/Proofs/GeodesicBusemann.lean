/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics

/-!
# Busemann functions of geodesic rays

On an event of probability one, each geodesic ray that escapes in both coordinates has a unique
additive field given by passage differences. This proves the characterization of A_π used in
Theorem 3.5(g) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/--
On the chosen event of probability one, each ray escaping in both coordinates has a unique
Busemann function A_π as in `eq:Api`.
-/
theorem Proof.geodesicBusemannEvent_spec (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2) :
    MeasurableSet (geodesicBusemannEvent μ hμ hmoment) ∧
    weightLaw μ (geodesicBusemannEvent μ hμ hmoment) = 1 ∧
    ∀ ω ∈ geodesicBusemannEvent μ hμ hmoment,
      ∀ π : GeodesicBusemannRay ω,
        ∃! A : LatticeField, IsGeodesicBusemann ω π.1 A := by
  -- Use the common event on which every ray escaping in both coordinates has a unique passage-limit
  -- cocycle.
  have hEvent := Classical.choose_spec
    (exists_full_event_unique_real_geodesic_cocycle μ hμ hmoment)
  refine ⟨hEvent.1, hEvent.2.1, ?_⟩
  intro ω hω π
  -- Unpack the ordinary ray and its two coordinate escape conditions.
  rcases π with ⟨γ, hγ⟩
  change γ ∈ semiInfiniteGeodesics ω (γ 0) ∧
    Tendsto (fun n : ℕ => (γ n).1) atTop atTop ∧
    Tendsto (fun n : ℕ => (γ n).2) atTop atTop at hγ
  rcases hγ with ⟨hGeo, hEscape₁, hEscape₂⟩
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω (γ 0) γ at hGeo
  rcases hGeo with ⟨hstart, hsteps, hsegments⟩
  exact hEvent.2.2 ω hω (γ 0) γ hstart hsteps hsegments hEscape₁ hEscape₂

/--
The field A_π is the unique recovering cocycle given by passage limits along its ray, as in
`eq:Api`.
-/
theorem Proof.geodesicBusemann_characterization
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (ω : GeodesicBusemannEnvironment μ hμ hmoment)
    (π : GeodesicBusemannRay ω.1) :
    IsGeodesicBusemann ω.1 π.1 A[ω, π] ∧
    ∀ A : LatticeField, IsGeodesicBusemann ω.1 π.1 A →
      A = A[ω, π] := by
  -- Apply uniqueness of the passage-limit cocycle to this environment and ray.
  have hEvent := Classical.choose_spec
    (exists_full_event_unique_real_geodesic_cocycle μ hμ hmoment)
  have hUnique := hEvent.2.2 ω.1 ω.2 (π.1 0) π.1 π.2.1.1 π.2.1.2.1
    π.2.1.2.2 π.2.2.1 π.2.2.2
  constructor
  · change IsGeodesicBusemann ω.1 π.1 (Classical.choose hUnique.exists)
    exact Classical.choose_spec hUnique.exists
  · intro A hA
    change A = Classical.choose hUnique.exists
    change hasPassageDifferenceLimits ω.1 π.1 A ∧ isAdditive A ∧
      recoversEnvironment ω.1 A ∧
      (∀ n : ℕ, A (π.1 n) (π.1 (n + 1)) = ω.1 (π.1 n)) at hA
    exact hUnique.unique hA (Classical.choose_spec hUnique.exists)

end LPP.NoThreeGeodesics
