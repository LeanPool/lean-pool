/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeEndpointContinuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIntervals
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation

/-!
# Measurable gradient-face endpoints

The infimum and supremum of a gradient face are its interval endpoints. Their first coordinates
are monotone functions of the direction coordinate and hence Borel measurable. This supports the
forward corrections in Lemma 7.2 of *Geodesics with a common direction in the planar corner
growth model*.

The endpoint formulas in `eq:face-ends` are used in `eq:Dpm` and `eq:chain-eta`.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.NoThreeGeodesics

/-- The infimum and supremum of a face are its interval endpoints (`eq:face-ends`). -/
private theorem faceEndpointCoordinates_eq_interval_endpoints
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∃ left right : Direction → Direction,
      (∀ ξ ζ, ζ ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1) ∧
      (∀ ξ ζ : Direction,
        𝒰[g, ξ] = 𝒰[g, ζ] ∨ Disjoint (𝒰[g, ξ]) (𝒰[g, ζ])) ∧
      (∀ ξ, faceLeftCoordinate g ξ = directionCoordinate (left ξ) ∧
        faceRightCoordinate g ξ = directionCoordinate (right ξ)) ∧
      (∀ ξ, directionCoordinate (left ξ) ≤ directionCoordinate ξ ∧
        directionCoordinate ξ ≤ directionCoordinate (right ξ)) := by
  obtain ⟨faceLeft, faceRight, hFace, hEqualOrDisjoint, _⟩ :=
    Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
  have hFaceInterval (ξ ζ : Direction) :
      ζ ∈ 𝒰[g, ξ] ↔
        (faceLeft ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (faceRight ξ).val.1 := by
    rw [(hFace ξ).2.1]
    rfl
  have hInterval (ξ ζ : Direction) :
      ζ ∈ 𝒰[g, ξ] ↔
        directionCoordinate (faceLeft ξ) ≤ directionCoordinate ζ ∧
          directionCoordinate ζ ≤ directionCoordinate (faceRight ξ) := by
    rw [(hFace ξ).2.1]
    rfl
  have hCenter (ξ : Direction) :
      directionCoordinate (faceLeft ξ) ≤ directionCoordinate ξ ∧
        directionCoordinate ξ ≤ directionCoordinate (faceRight ξ) := by
    have hSelf : ξ ∈ 𝒰[g, ξ] := by
      change shapeGradient g ξ = shapeGradient g ξ
      rfl
    exact (hInterval ξ ξ).mp hSelf
  have hLeftMem (ξ : Direction) : faceLeft ξ ∈ 𝒰[g, ξ] := by
    apply (hInterval ξ (faceLeft ξ)).mpr
    exact ⟨le_rfl, (hCenter ξ).1.trans (hCenter ξ).2⟩
  have hRightMem (ξ : Direction) : faceRight ξ ∈ 𝒰[g, ξ] := by
    apply (hInterval ξ (faceRight ξ)).mpr
    exact ⟨(hCenter ξ).1.trans (hCenter ξ).2, le_rfl⟩
  have hLeftLower (ξ : Direction) {x : ℝ}
      (hx : x ∈ directionCoordinate '' 𝒰[g, ξ]) :
      directionCoordinate (faceLeft ξ) ≤ x := by
    rcases hx with ⟨η, hη, rfl⟩
    exact (hInterval ξ η).mp hη |>.1
  have hRightUpper (ξ : Direction) {x : ℝ}
      (hx : x ∈ directionCoordinate '' 𝒰[g, ξ]) :
      x ≤ directionCoordinate (faceRight ξ) := by
    rcases hx with ⟨η, hη, rfl⟩
    exact (hInterval ξ η).mp hη |>.2
  -- Identify the infimum and supremum with the interval endpoints (`eq:face-ends`).
  have hLeftEndpoint (ξ : Direction) :
      faceLeftCoordinate g ξ = directionCoordinate (faceLeft ξ) := by
    unfold faceLeftCoordinate
    have hMem : directionCoordinate (faceLeft ξ) ∈ directionCoordinate '' 𝒰[g, ξ] :=
      ⟨faceLeft ξ, hLeftMem ξ, rfl⟩
    exact IsLeast.csInf_eq ⟨hMem, fun x hx => hLeftLower ξ hx⟩
  have hRightEndpoint (ξ : Direction) :
      faceRightCoordinate g ξ = directionCoordinate (faceRight ξ) := by
    unfold faceRightCoordinate
    have hMem : directionCoordinate (faceRight ξ) ∈ directionCoordinate '' 𝒰[g, ξ] :=
      ⟨faceRight ξ, hRightMem ξ, rfl⟩
    exact IsGreatest.csSup_eq ⟨hMem, fun x hx => hRightUpper ξ hx⟩
  refine ⟨faceLeft, faceRight, ?_, hEqualOrDisjoint, ?_, hCenter⟩
  · intro ξ
    exact hFaceInterval ξ
  · intro ξ
    exact ⟨hLeftEndpoint ξ, hRightEndpoint ξ⟩

/-- The infimum and supremum of the face coordinates are monotone in the direction coordinate
and Borel (`eq:Dpm`, `eq:chain-eta`). -/
theorem face_endpoint_coordinates_monotone_and_measurable
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    (∀ ξ ζ : Direction, directionCoordinate ξ ≤ directionCoordinate ζ →
      faceLeftCoordinate g ξ ≤ faceLeftCoordinate g ζ ∧
        faceRightCoordinate g ξ ≤ faceRightCoordinate g ζ) ∧
      Measurable (faceLeftCoordinate g) ∧ Measurable (faceRightCoordinate g) := by
  obtain ⟨faceLeft, faceRight, hFaceInterval, hEqualOrDisjoint, hEndpoints, hCenter⟩ :=
    faceEndpointCoordinates_eq_interval_endpoints μ hμ hneg hpos g hShape
  have hIntervalRaw (ξ : Direction) :
      𝒰[g, ξ] =
        {η | (faceLeft ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (faceRight ξ).val.1} := by
    ext η
    exact hFaceInterval ξ η
  have hBounds (ξ : Direction) :
      (faceLeft ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (faceRight ξ).val.1 := by
    exact_mod_cast hCenter ξ
  have hMonotone (ξ ζ : Direction)
      (hξζ : directionCoordinate ξ ≤ directionCoordinate ζ) :
      faceLeftCoordinate g ξ ≤ faceLeftCoordinate g ζ ∧
        faceRightCoordinate g ξ ≤ faceRightCoordinate g ζ := by
    have hCoordinate : ξ.val.1 ≤ ζ.val.1 := by exact_mod_cast hξζ
    rcases hEqualOrDisjoint ξ ζ with hSame | hDisjoint
    · have hSameBounds := interval_bounds_eq_of_same_set (gFace g ξ)
        (faceLeft ξ) (faceRight ξ) (faceLeft ζ) (faceRight ζ)
        (fun η => hFaceInterval ξ η)
        (fun η => by rw [hSame]; exact hFaceInterval ζ η)
        ⟨ξ, by change shapeGradient g ξ = shapeGradient g ξ; rfl⟩
      rw [(hEndpoints ξ).1, (hEndpoints ζ).1,
        (hEndpoints ξ).2, (hEndpoints ζ).2]
      exact ⟨by exact_mod_cast hSameBounds.1.le,
        by exact_mod_cast hSameBounds.2.le⟩
    · have hZetaNotMem : ζ ∉ 𝒰[g, ξ] := by
        intro hζ
        exact (Set.disjoint_left.mp hDisjoint) hζ (by
          change shapeGradient g ζ = shapeGradient g ζ
          rfl)
      have hLeftOrder : (faceLeft ξ).val.1 ≤ ζ.val.1 :=
        le_trans (hBounds ξ).1 hCoordinate
      have hRightGap : (faceRight ξ).val.1 < ζ.val.1 := by
        have hNotLe : ¬ ζ.val.1 ≤ (faceRight ξ).val.1 := by
          intro hζ
          apply hZetaNotMem
          exact (hFaceInterval ξ ζ).mpr ⟨hLeftOrder, hζ⟩
        exact lt_of_not_ge hNotLe
      have hGap := (exterior_face_separation g faceLeft faceRight
        hIntervalRaw hBounds ξ ζ).2 hRightGap
      rw [(hEndpoints ξ).1, (hEndpoints ζ).1,
        (hEndpoints ξ).2, (hEndpoints ζ).2]
      have hLeftEndpointOrder : (faceLeft ξ).val.1 ≤ (faceLeft ζ).val.1 :=
        le_trans (le_trans (hBounds ξ).1 (hBounds ξ).2) (le_of_lt hGap)
      have hRightEndpointOrder : (faceRight ξ).val.1 ≤ (faceRight ζ).val.1 :=
        le_trans (le_of_lt hGap) (le_trans (hBounds ζ).1 (hBounds ζ).2)
      exact ⟨by exact_mod_cast hLeftEndpointOrder,
        by exact_mod_cast hRightEndpointOrder⟩
  -- Transport monotone measurability back to directions for `eq:Dpm`.
  let e := LPP.Busemann.directionCoordinateHomeomorph
  have hCoordinateOfInverse (t : Set.Ioo (0 : ℝ) 1) :
      directionCoordinate (e.symm t) = t.val := by
    dsimp [directionCoordinate, e, LPP.Busemann.directionCoordinateHomeomorph]
    exact Real.coe_toNNReal _ t.property.1.le
  let faceLeftOnIoo : Set.Ioo (0 : ℝ) 1 → ℝ :=
    fun t => faceLeftCoordinate g (e.symm t)
  let faceRightOnIoo : Set.Ioo (0 : ℝ) 1 → ℝ :=
    fun t => faceRightCoordinate g (e.symm t)
  have hLeftMono : Monotone faceLeftOnIoo := by
    intro x y hxy
    exact (hMonotone (e.symm x) (e.symm y) (by
      rw [hCoordinateOfInverse x, hCoordinateOfInverse y]
      exact_mod_cast hxy)).1
  have hRightMono : Monotone faceRightOnIoo := by
    intro x y hxy
    exact (hMonotone (e.symm x) (e.symm y) (by
      rw [hCoordinateOfInverse x, hCoordinateOfInverse y]
      exact_mod_cast hxy)).2
  have hLeftMeasurable : Measurable faceLeftOnIoo := hLeftMono.measurable
  have hRightMeasurable : Measurable faceRightOnIoo := hRightMono.measurable
  have hLeftMeasurableDirection : Measurable (faceLeftCoordinate g) := by
    have hComposition : Measurable (faceLeftOnIoo ∘ e) :=
      hLeftMeasurable.comp e.continuous.measurable
    have hEqual : faceLeftCoordinate g = faceLeftOnIoo ∘ e := by
      funext ξ
      simp only [Function.comp_apply, faceLeftOnIoo]
      rw [e.symm_apply_apply]
    exact hEqual ▸ hComposition
  have hRightMeasurableDirection : Measurable (faceRightCoordinate g) := by
    have hComposition : Measurable (faceRightOnIoo ∘ e) :=
      hRightMeasurable.comp e.continuous.measurable
    have hEqual : faceRightCoordinate g = faceRightOnIoo ∘ e := by
      funext ξ
      simp only [Function.comp_apply, faceRightOnIoo]
      rw [e.symm_apply_apply]
    exact hEqual ▸ hComposition
  exact ⟨hMonotone, hLeftMeasurableDirection, hRightMeasurableDirection⟩

end LPP.NoThreeGeodesics
