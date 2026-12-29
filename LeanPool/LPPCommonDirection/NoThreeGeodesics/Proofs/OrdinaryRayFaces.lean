/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
import LeanPool.LPPCommonDirection.Busemann.Geometry.OrdinaryGeodesicInterior
import LeanPool.LPPCommonDirection.Busemann.Process.AxisGeodesics
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.OrdinaryGeodesics
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
import Mathlib.Tactic

/-!
# Gradient faces of nontrivial geodesics

On one event of probability one, every nontrivial geodesic is directed into an interior gradient
face. Axis-directed geodesics are first shown to be the trivial axis rays, as required in
Theorem 3.5(e) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open LPP.GeodesicGeometry
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/--
Every nontrivial ordinary ray is directed into an interior gradient face on one measurable full
event (Theorem 3.5(e)).
-/
theorem exists_ordinary_ray_face_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∃ A : Set WeightEnvironment,
      MeasurableSet A ∧ environmentLaw μ A = 1 ∧
      ∀ ω ∈ A, ∀ (u : Lattice) (π : ℕ → Lattice),
        π ∈ 𝒢[ω,u] → IsNontrivialRay π →
        ∃ ξ : Direction, IsFaceDirected g ξ π := by
  classical
  -- Classify ordinary geodesics on a common event for the given shape.
  obtain ⟨AOrd, hAOrdMeas, hAOrdProb, _hAOrdInvariant, hOrdinary, _hStrict⟩ :=
    LPP.GeodesicGeometry.Canonical.exists_canonical_ordinary_geodesic_event
      μ hμ hmoment g.val hShape
  -- Axis-directed geodesics are trivial on a common event.
  obtain ⟨AAxis, hAAxisMeas, hAAxisProb, hAxis⟩ :=
    exists_full_event_axis_directed_geodesic_eq_axis μ hμ hmoment
  let A := AOrd ∩ AAxis
  have hAMeas : MeasurableSet A := hAOrdMeas.inter hAAxisMeas
  have hAProb : environmentLaw μ A = 1 := by
    calc
      environmentLaw μ A = environmentLaw μ AAxis :=
        Measure.measure_inter_eq_of_ae ((mem_ae_iff_prob_eq_one hAOrdMeas).mpr hAOrdProb)
      _ = 1 := hAAxisProb
  refine ⟨A, hAMeas, hAProb, ?_⟩
  intro ω hω u π hπ hNontrivial
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
  have hClassification := hOrdinary ω hω.1 u π hπ
  obtain ⟨ζ, hDirected⟩ := hClassification
  rcases hπ with ⟨hStart, hSteps, hSegments⟩
  have hAxisCase := hAxis ω hω.2 u π hStart hSteps hSegments
  -- A north-axis limit forces the entire ray to be the north axis.
  have hNotNorth : ¬ (∀ η : ℝ × ℝ, MapClusterPt η atTop
        (fun n : ℕ => (((π n).1 : ℝ) / (n : ℝ),
          ((π n).2 : ℝ) / (n : ℝ))) → η = ((0 : ℝ), (1 : ℝ))) := by
    intro hNorth
    have hLimit := ordinary_ray_normalized_tendsto_of_unique_cluster
      u π hStart hSteps 0 (by
        intro η hη
        simpa only [sub_zero] using hNorth η hη)
    have hAxisNorth := hAxisCase.1 hLimit.fst_nhds
    obtain ⟨n, hEastStep⟩ := hNontrivial.1
    have hFirst := congrArg Prod.fst hEastStep
    rw [hAxisNorth (n + 1), hAxisNorth n] at hFirst
    simp only [Prod.fst_add] at hFirst
    omega
  -- An east-axis limit forces the entire ray to be the east axis.
  have hNotEast : ¬ (∀ η : ℝ × ℝ, MapClusterPt η atTop
        (fun n : ℕ => (((π n).1 : ℝ) / (n : ℝ),
          ((π n).2 : ℝ) / (n : ℝ))) → η = ((1 : ℝ), (0 : ℝ))) := by
    intro hEast
    have hLimit := ordinary_ray_normalized_tendsto_of_unique_cluster
      u π hStart hSteps 1 (by
        intro η hη
        simpa only [sub_self] using hEast η hη)
    have hEastLimit : Tendsto (fun n : ℕ => ((π n).2 : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
      simpa only [sub_self] using hLimit.snd_nhds
    have hAxisEast : ∀ n : ℕ, π n = u + ((n : ℤ), (0 : ℤ)) :=
      hAxisCase.2 hEastLimit
    obtain ⟨n, hNorthStep⟩ := hNontrivial.2
    have hSecond := congrArg Prod.snd hNorthStep
    rw [hAxisEast (n + 1), hAxisEast n] at hSecond
    simp only [Prod.snd_add] at hSecond
    omega
  by_cases hInterior : 0 < ζ.val.1 ∧ 0 < ζ.val.2
  · let ξI : Direction := ⟨ζ.val, ⟨hInterior.1, hInterior.2, ζ.property⟩⟩
    -- In the interior, the canonical support union is exactly the given face.
    have hDiff : DifferentiableAt ℝ (quadrantExtension g.val)
        (quadrantInclusion ξI.val) :=
      g.property _ (by exact_mod_cast ξI.property.1)
        (by exact_mod_cast ξI.property.2.1)
    -- Differentiability makes the two support selectors and their faces equal.
    have hTiltEq :=
      oneSidedSupportTilt_eq_of_differentiable μ g.val hShape ξI hDiff
    have hTilts :
        oneSidedSupportTilt μ g.val hShape ξI false =
          oneSidedSupportTilt μ g.val hShape ξI true := by
      simpa only using hTiltEq
    have hSupports := oneSidedSupportTilt_supports_and_extreme μ g.val hShape ξI
    have hFaceEq := Proof.gFace_eq_supportFace μ g hShape ξI
      (oneSidedSupportTilt μ g.val hShape ξI false) hSupports.1
    have hDirectedInterior : GeodesicGeometry.IsDirectedInto π
        (Subtype.val '' supportFacesUnion g.val
          (oneSidedSupportTilt μ g.val hShape ξI false)
          (oneSidedSupportTilt μ g.val hShape ξI true)) := by
      simpa [directionSupportFaces, hInterior, ξI] using hDirected
    refine ⟨ξI, ?_⟩
    change GeodesicGeometry.IsDirectedInto π
      (Subtype.val '' gFace g ξI)
    intro η hη
    obtain ⟨q, hq, hCoordinates⟩ := hDirectedInterior η hη
    obtain ⟨ηI, hFaceUnion, hηIq⟩ := hq
    subst q
    have hFace : ηI ∈ supportFace g.val
        (oneSidedSupportTilt μ g.val hShape ξI false) := by
      simpa only [supportFacesUnion, hTilts, Set.union_self] using hFaceUnion
    have hGradientFace : ηI ∈ gFace g ξI := by
      rw [hFaceEq]
      exact hFace
    refine ⟨ηI.val, ⟨ηI, hGradientFace, rfl⟩, ?_⟩
    simpa only [quadrantInclusion] using hCoordinates
  · rcases not_and_or.mp hInterior with hFirstNotPos | hSecondNotPos
    · have hFirstZero : ζ.val.1 = 0 :=
        le_antisymm (le_of_not_gt hFirstNotPos) bot_le
      have hSecondOne : ζ.val.2 = 1 := by
        have hSum : (ζ.val.1 : ℝ) + (ζ.val.2 : ℝ) = 1 := ζ.property
        have hFirstReal : (ζ.val.1 : ℝ) = 0 := by exact_mod_cast hFirstZero
        rw [hFirstReal] at hSum
        have hSecondReal : (ζ.val.2 : ℝ) = 1 := by
          simpa only [zero_add] using hSum
        exact_mod_cast hSecondReal
      have hNorthValue : ζ.val = ((0 : ℝ≥0), (1 : ℝ≥0)) := by
        ext
        · exact_mod_cast hFirstZero
        · exact_mod_cast hSecondOne
      have hSingleton : directionSupportFaces μ g.val hShape ζ = {ζ.val} := by
        simp [directionSupportFaces, hInterior]
      have hNorth : ∀ η : ℝ × ℝ, MapClusterPt η atTop
          (fun n : ℕ => (((π n).1 : ℝ) / (n : ℝ),
            ((π n).2 : ℝ) / (n : ℝ))) → η = ((0 : ℝ), (1 : ℝ)) := by
        intro η hη
        have hImage := hDirected η hη
        rw [hSingleton] at hImage
        rcases hImage with ⟨q, hq, hqη⟩
        have hqValue : q = ζ.val := by simpa using hq
        subst q
        calc
          η = quadrantInclusion ζ.val := hqη.symm
          _ = ((0 : ℝ), (1 : ℝ)) := by simp [quadrantInclusion, hNorthValue]
      exact False.elim (hNotNorth hNorth)
    · have hSecondZero : ζ.val.2 = 0 :=
        le_antisymm (le_of_not_gt hSecondNotPos) bot_le
      have hFirstOne : ζ.val.1 = 1 := by
        have hSum : (ζ.val.1 : ℝ) + (ζ.val.2 : ℝ) = 1 := ζ.property
        have hSecondReal : (ζ.val.2 : ℝ) = 0 := by exact_mod_cast hSecondZero
        rw [hSecondReal] at hSum
        have hFirstReal : (ζ.val.1 : ℝ) = 1 := by
          simpa only [add_zero] using hSum
        exact_mod_cast hFirstReal
      have hEastValue : ζ.val = ((1 : ℝ≥0), (0 : ℝ≥0)) := by
        ext
        · exact_mod_cast hFirstOne
        · exact_mod_cast hSecondZero
      have hSingleton : directionSupportFaces μ g.val hShape ζ = {ζ.val} := by
        simp [directionSupportFaces, hInterior]
      have hEast : ∀ η : ℝ × ℝ, MapClusterPt η atTop
          (fun n : ℕ => (((π n).1 : ℝ) / (n : ℝ),
            ((π n).2 : ℝ) / (n : ℝ))) → η = ((1 : ℝ), (0 : ℝ)) := by
        intro η hη
        have hImage := hDirected η hη
        rw [hSingleton] at hImage
        rcases hImage with ⟨q, hq, hqη⟩
        have hqValue : q = ζ.val := by simpa using hq
        subst q
        calc
          η = quadrantInclusion ζ.val := hqη.symm
          _ = ((1 : ℝ), (0 : ℝ)) := by simp [quadrantInclusion, hEastValue]
      exact False.elim (hNotEast hEast)

end LPP.NoThreeGeodesics
