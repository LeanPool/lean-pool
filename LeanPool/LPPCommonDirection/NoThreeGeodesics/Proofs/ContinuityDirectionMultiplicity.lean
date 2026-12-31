/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DeterministicTieMultiplicity
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicGeometryAgreement
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ContinuityDirectionTies
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannSandwich

/-!
# Multiplicity at continuity directions

At a continuity direction all ties lie on one antidiagonal. The deterministic bound for
calibrated rays then gives at most two face-directed geodesics from each root. This supports
Proposition 7.4 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- *Geodesics with a common direction*, Proposition 7.4.

At a continuity direction all ties lie on one antidiagonal, and each root has at most two
face-directed geodesics. -/
theorem continuity_direction_ties_and_multiplicity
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
  classical
  obtain ⟨E, hESubsetProcess, _hESubsetApi, hEMeas, hEFull, hSandwich⟩ :=
    exists_geodesic_busemann_sandwich_and_calibration μ hμ hneg hpos g hShape P
  have hEAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEMeas).mpr hEFull
  -- Intersect the continuity tie-level event with the sandwich event.
  filter_upwards
    [continuity_direction_ties_on_one_level μ hμ hneg hpos g hShape P, hEAE] with
    ω hContinuityTies hE
  intro ξ hContinuity
  have hSameBranches : P.minus ξ ω = P.plus ξ ω := by
    apply not_not.mp
    intro hDifferent
    apply hContinuity
    change P.minus ξ ω ≠ P.plus ξ ω
    exact hDifferent
  have hPEvent : ω ∈ P.event := hESubsetProcess hE
  rcases P.cocycles_on_event ω hPEvent ξ with ⟨hAdditive, hRecovery, _, _⟩
  -- The process supplies the recovering cocycle at this sample and direction.
  let B : RecoveringCocycle ω := ⟨P.minus ξ ω, ⟨hAdditive, hRecovery⟩⟩
  have hTieLevel : ∀ x y, HasTie B.val x → HasTie B.val y →
      antidiagonalLevel x = antidiagonalLevel y := by
    intro x y hTieX hTieY
    exact hContinuityTies ξ hContinuity x y hTieX hTieY
  have hFieldAtMost (u : Lattice) :
      HasAtMostTwo (fieldGeodesics ω B.val u) :=
    field_geodesics_at_most_two_of_one_tie_level ω B u hTieLevel
  -- Sandwich calibration places every face-directed ray in this field.
  have hFaceIncluded (u : Lattice) (π : ℕ → Lattice)
      (hπ : π ∈ faceDirectedGeodesics ω g ξ u) :
      π ∈ fieldGeodesics ω B.val u := by
    obtain ⟨_hDomain, _hVersion, _hAπ, _hLower, _hUpper, hCalibration⟩ :=
      hSandwich ω hE ξ u π hπ.1 hπ.2
    exact (Proof.mem_fieldGeodesics_iff ω B u π).2
      (hCalibration hSameBranches false)
  constructor
  · intro x y hTieX hTieY
    exact hContinuityTies ξ hContinuity x y hTieX hTieY
  -- Restrict the deterministic field bound to the face-directed rays.
  · intro u
    rcases hFieldAtMost u with ⟨π₁, π₂, hContains⟩
    refine ⟨π₁, π₂, ?_⟩
    intro π hπ
    exact hContains (hFaceIncluded u π hπ)

end LPP.NoThreeGeodesics
