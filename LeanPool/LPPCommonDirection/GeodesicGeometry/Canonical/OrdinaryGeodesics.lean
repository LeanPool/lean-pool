/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeShapeIdentification
public import LeanPool.LPPCommonDirection.Busemann.Process.OrdinaryGeodesicDirectedness
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionSupportFaces
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsSemiInfiniteGeodesic
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.StrictConcavityDirections
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
public import LeanPool.LPPCommonDirection.Martin2004.Shape.ExpectedRateShape

/-!
# Directions of ordinary geodesics

On one measurable invariant event, every ordinary geodesic is directed into a one-sided
support-face union. Strict concavity then gives normalized convergence, as in Theorem A.4(a),
Theorem A.4(d) and Remark A.5 of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann LPP.GeodesicGeometry
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry.Canonical

/-- Theorem A.4(a), Theorem A.4(d), and Remark A.5: for the given shape,
ordinary rays are directed into one-sided support faces on a measurable full
invariant event, and strict concavity gives normalized convergence there. -/
theorem exists_canonical_ordinary_geodesic_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g) :
    ∃ E : Set Environment, MeasurableSet E ∧ environmentLaw μ E = 1 ∧
      (∀ (z : Lattice) (ω : Environment),
        ω ∈ E → environmentTranslationEquiv z ω ∈ E) ∧
      (∀ ω ∈ E, ∀ (x : Lattice) (π : ℕ → Lattice),
        IsSemiInfiniteGeodesic ω x π →
        ∃ ζ : {q : Quadrant // q ∈ closedUnitDirections},
          IsDirectedInto π (directionSupportFaces μ g hShape ζ)) ∧
      (StrictConcaveOn ℝ (quadrantInclusion '' closedUnitDirections)
          (quadrantExtension g) →
        ∀ ω ∈ E, ∀ (x : Lattice) (π : ℕ → Lattice),
          IsSemiInfiniteGeodesic ω x π →
          ∃ ζ : {q : Quadrant // q ∈ closedUnitDirections},
            Tendsto
              (fun n : ℕ =>
                (((π n).1 : ℝ) / (n : ℝ), ((π n).2 : ℝ) / (n : ℝ)))
              atTop (𝓝 (quadrantInclusion ζ.val))) := by
  classical
  -- Identify the given shape as the expected-rate shape.
  have hExpected :=
    LPP.GeodesicGeometry.expected_rate_shape_of_shape_function μ hmoment g hShape
  -- Use the ordinary-ray event, including its axis alternatives.
  obtain ⟨gNative, hNativeExpected, hLeft, hRight, hNativeExtreme,
    A, hAMeas, hAprob, hOrdinary⟩ :=
    LPP.Busemann.exists_full_event_ordinary_geodesics_directed_into_support_faces
      μ hμ hmoment
  have hShapeEq : gNative = g :=
    LPPDifferentiability.isExpectedRateShape_unique μ hNativeExpected hExpected
  subst gNative
  -- The extreme supporting tilts are the negative one-sided gradients of the given shape.
  have hHomogeneous : ∀ (c : ℝ≥0) (z : Quadrant),
      g (c • z) = (c : ℝ) * g z := hShape.2.1
  have hSelectedExtreme := oneSidedSupportTilt_supports_and_extreme μ g hShape
  obtain ⟨hLeftEq, hRightEq⟩ :=
    LPP.Busemann.extreme_support_selectors_eq g hHomogeneous hLeft hRight
      (fun ξ => oneSidedSupportTilt μ g hShape ξ false)
      (fun ξ => oneSidedSupportTilt μ g hShape ξ true)
      hNativeExtreme hSelectedExtreme
  -- Take a measurable invariant subset of full measure on the environment space.
  have hAae : ∀ᵐ ω ∂environmentLaw μ, ω ∈ A :=
    (mem_ae_iff_prob_eq_one hAMeas).mpr hAprob
  obtain ⟨E, hEMeas, hEprob, hEinv, hEsub⟩ :=
    exists_invariant_full_subset μ A hAae
  have hOrdinary : ∀ ω ∈ E, ∀ (x : Lattice) (π : ℕ → Lattice),
      IsSemiInfiniteGeodesic ω x π →
      ∃ ζ : {q : Quadrant // q ∈ closedUnitDirections},
        IsDirectedInto π (directionSupportFaces μ g hShape ζ) := by
    intro ω hω x π hπ
    rcases hπ with ⟨hstart, hsteps, hsegments⟩
    obtain ⟨ζ, hζ, hCluster⟩ :=
      hOrdinary ω (hEsub hω) x π hstart hsteps hsegments
    let ζ' : {q : Quadrant // q ∈ closedUnitDirections} := ⟨ζ, hζ⟩
    refine ⟨ζ', ?_⟩
    intro η hη
    rcases hCluster with hNorth | hEast | ⟨ξ, hξ, hInteriorCluster⟩
    · rcases hNorth with ⟨hAxis, hAll⟩
      subst ζ
      change ∃ q : Quadrant, q ∈ directionSupportFaces μ g hShape
        ⟨(0, 1), hζ⟩ ∧ quadrantInclusion q = η
      refine ⟨(0, 1), ?_, ?_⟩
      · simp [directionSupportFaces]
      · simpa [quadrantInclusion] using (hAll η hη).symm
    · rcases hEast with ⟨hAxis, hAll⟩
      subst ζ
      change ∃ q : Quadrant, q ∈ directionSupportFaces μ g hShape
        ⟨(1, 0), hζ⟩ ∧ quadrantInclusion q = η
      refine ⟨(1, 0), ?_, ?_⟩
      · simp [directionSupportFaces]
      · simpa [quadrantInclusion] using (hAll η hη).symm
    · rcases hInteriorCluster η hη with ⟨ηI, hCoords, hFace⟩
      let ζI : {q : Quadrant // q ∈ closedUnitDirections} :=
        ⟨ξ.val, ξ.property.2.2⟩
      have hζI : ζI = ζ' := Subtype.ext hξ
      have hSupportFacesUnion : ηI ∈ supportFacesUnion g
          (oneSidedSupportTilt μ g hShape ξ false)
          (oneSidedSupportTilt μ g hShape ξ true) := by
        simpa only [hLeftEq, hRightEq] using hFace
      have hηIDir : ηI.val ∈ directionSupportFaces μ g hShape ζI := by
        have hInterior : 0 < ζI.val.1 ∧ 0 < ζI.val.2 := by
          exact ⟨ξ.property.1, ξ.property.2.1⟩
        simp only [directionSupportFaces, dite_eq_left hInterior]
        exact ⟨ηI, hSupportFacesUnion, rfl⟩
      have hηDir : ηI.val ∈ directionSupportFaces μ g hShape ζ' := by
        simpa only [hζI] using hηIDir
      refine ⟨ηI.val, hηDir, ?_⟩
      simpa [quadrantInclusion] using hCoords
  refine ⟨E, hEMeas, hEprob, hEinv, hOrdinary, ?_⟩
  intro hStrict ω hω x π hπ
  obtain ⟨ζ, hDirected⟩ := hOrdinary ω hω x π hπ
  rcases hπ with ⟨hstart, hsteps, _hsegments⟩
  exact ⟨ζ,
    normalizedRay_tendsto_of_strictConcavity_and_directedInto
      μ g hShape hStrict ζ x π hstart hsteps hDirected⟩

end LPP.GeodesicGeometry.Canonical
