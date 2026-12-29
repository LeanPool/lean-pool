/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveringPathOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannSandwich
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry

/-!
# Ordinary ray extrema

Theorem 3.5(h): both selected extremes are face-directed and bound every ordinary ray in that
face.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-!
# Extremal geodesics in a gradient face

The selected leftmost and rightmost branch geodesics are directed into the same face. Every
geodesic directed into that face lies between them, as in Theorem 3.5(h) of *Geodesics with a
common direction in the planar corner growth model*.
-/

/--
Theorem 3.5(h): both selected extremes are face-directed and bound every ordinary ray in that
face.
-/
theorem exists_ordinary_ray_extrema_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2) (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment, MeasurableSet E ∧ weightLaw μ E = 1 ∧ E ⊆ P.event ∧
      ∀ ω ∈ E, ∀ (ξ : Direction) (u : Lattice),
      leftmostGeodesic P ω ξ u ∈ faceDirectedGeodesics ω g ξ u ∧
      rightmostGeodesic P ω ξ u ∈ faceDirectedGeodesics ω g ξ u ∧
      ∀ π ∈ faceDirectedGeodesics ω g ξ u, ∀ n : ℕ,
      (leftmostGeodesic P ω ξ u n).1 ≤ (π n).1 ∧
        (π n).1 ≤ (rightmostGeodesic P ω ξ u n).1 := by
  classical
  -- Intersect the sandwich event with the selected-ray event.
  obtain ⟨EA, hEAP, intoA, hEAmeas, hEAfull, hSandwich⟩ :=
    exists_geodesic_busemann_sandwich_and_calibration μ hμ hneg hpos g hShape P
  have hMoment := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  obtain ⟨ES, hESmeas, hESfull, _hESshift, _hESP, hSelected⟩ :=
    exists_selected_ray_geometry_event μ hμ hMoment g hShape P
  let E : Set WeightEnvironment := EA ∩ ES
  have hEmeas : MeasurableSet E := hEAmeas.inter hESmeas
  have hEAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ EA :=
    (mem_ae_iff_prob_eq_one hEAmeas).2 hEAfull
  have hESAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ ES :=
    (mem_ae_iff_prob_eq_one hESmeas).2 hESfull
  have hEAE' : ∀ᵐ ω ∂weightLaw μ, ω ∈ E := by
    filter_upwards [hEAE, hESAE] with ω hωA hωS
    exact ⟨hωA, hωS⟩
  have hEfull : weightLaw μ E = 1 :=
    (mem_ae_iff_prob_eq_one hEmeas).1 hEAE'
  refine ⟨E, hEmeas, hEfull, ?_, ?_⟩
  · intro ω hω
    exact hEAP hω.1
  · intro ω hω ξ u
    have hSelectedω := hSelected ω hω.2 ξ u
    rcases hSelectedω with ⟨hLeftSelected, hRightSelected, _hFieldRays⟩
    constructor
    · change GeodesicGeometry.IsSemiInfiniteGeodesic ω u
          (leftmostGeodesic P ω ξ u) ∧
        IsFaceDirected g ξ (leftmostGeodesic P ω ξ u)
      simpa [leftmostGeodesic, branchField] using hLeftSelected
    constructor
    · change GeodesicGeometry.IsSemiInfiniteGeodesic ω u
          (rightmostGeodesic P ω ξ u) ∧
        IsFaceDirected g ξ (rightmostGeodesic P ω ξ u)
      simpa [rightmostGeodesic, branchField] using hRightSelected
    · intro π hπ n
      rcases hπ with ⟨hπGeo, hπDirected⟩
      have hSandπ := hSandwich ω hω.1 ξ u π hπGeo hπDirected
      rcases hSandπ with ⟨hDomainπ, _hVersion, hIsBusemann, hLowerOrder, hUpperOrder,
        _hCalibratesOfBranchesEq⟩
      let ωA : GeodesicBusemannEnvironment μ hμ hMoment := ⟨ω, intoA hω.1⟩
      let πA : GeodesicBusemannRay ω := ⟨π, hDomainπ⟩
      let Aπ := A[ωA, πA]
      change IsGeodesicBusemann ω π Aπ at hIsBusemann
      change cocycleSoutheastLE (P.minus ξ ω) Aπ at hLowerOrder
      change cocycleSoutheastLE Aπ (P.plus ξ ω) at hUpperOrder
      change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπGeo
      rcases hπGeo with ⟨hStart, hRay, _hSegments⟩
      rcases hIsBusemann with ⟨_hLimits, _hAdditive, hRecovery, hCalibration⟩
      -- Calibration puts the ray between the two signed paths of its A_π field.
      have hCalibrated :=
        calibrated_ray_between_recovering_paths
          ω Aπ hRecovery u π hRay hStart
          hCalibration n
      -- Same-tie order transfers each signed bound to the branch endpoints.
      have hLeftOrder :
          (leftmostGeodesic P ω ξ u n).1 ≤
            (GeodesicGeometry.signedCocyclePath
              Aπ false u n).1 := by
        simpa only [leftmostGeodesic, selectedCocycleGeodesic] using
          recovering_signedCocyclePath_fst_le ω (P.minus ξ ω) Aπ
            (P.cocycles_on_event ω (hEAP hω.1) ξ).2.1 hRecovery
            hLowerOrder false u n
      have hRightOrder :
          (GeodesicGeometry.signedCocyclePath
            Aπ true u n).1 ≤
            (rightmostGeodesic P ω ξ u n).1 := by
        simpa only [rightmostGeodesic, selectedCocycleGeodesic] using
          recovering_signedCocyclePath_fst_le ω Aπ (P.plus ξ ω)
            hRecovery (P.cocycles_on_event ω (hEAP hω.1) ξ).2.2.2
            hUpperOrder true u n
      exact ⟨hLeftOrder.trans hCalibrated.1,
        hCalibrated.2.trans hRightOrder⟩


end LPP.NoThreeGeodesics
