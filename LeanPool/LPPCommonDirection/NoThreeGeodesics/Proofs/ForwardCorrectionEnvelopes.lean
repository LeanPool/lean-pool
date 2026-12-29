/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictDirectionSequences
public import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import Mathlib.Tactic
import Mathlib.Topology.Order.OrderClosed

/-!
# Directional envelopes at face endpoints

The first coordinate identifies interior directions with the open unit interval. Infima and
suprema over dense sets recover the one-sided diagonal Busemann limits at face endpoints. This
supports the forward corrections in Lemma 7.2 of *Geodesics with a common direction in the
planar corner growth model*.

The envelopes give the correction identity in `eq:Dpm`.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- The first-coordinate chart from Section 2.1, used for the endpoints in `eq:face-ends`. -/
noncomputable abbrev directionCoordinateHomeomorph :
    Direction ≃ₜ Set.Ioo (0 : ℝ) 1 :=
  LPP.Busemann.directionCoordinateHomeomorph

/-- The diagonal Busemann correction in equation `eq:Dpm`. -/
def branchDiagonalCorrection
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (x : Lattice)
    (ξ : Direction) (plus : Bool) (ω : WeightEnvironment) : ℝ :=
  busemannBranch P ξ plus ω (x + e₁) (x + e₂) -
    (ω (x + e₁) - ω (x + e₂))

private theorem direction_coordinate_right_neBot (ξ : Direction) :
    NeBot (𝓝[{ζ : Direction | directionCoordinate ξ < directionCoordinate ζ}] ξ) := by
  obtain ⟨_, right, hSide, _, hRight⟩ :=
    exists_strict_left_right_direction_sequences ξ
  have hRightWithin :
      Tendsto right atTop
        (𝓝[{ζ : Direction | directionCoordinate ξ < directionCoordinate ζ}] ξ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hRight, Filter.Eventually.of_forall fun n => ?_⟩
    change directionCoordinate ξ < directionCoordinate (right n)
    exact_mod_cast (hSide n).2
  exact Filter.Tendsto.neBot hRightWithin

private theorem direction_coordinate_left_neBot (ξ : Direction) :
    NeBot (𝓝[{ζ : Direction | directionCoordinate ζ < directionCoordinate ξ}] ξ) := by
  obtain ⟨left, _, hSide, hLeft, _⟩ :=
    exists_strict_left_right_direction_sequences ξ
  have hLeftWithin :
      Tendsto left atTop
        (𝓝[{ζ : Direction | directionCoordinate ζ < directionCoordinate ξ}] ξ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hLeft, Filter.Eventually.of_forall fun n => ?_⟩
    change directionCoordinate (left n) < directionCoordinate ξ
    exact_mod_cast (hSide n).1
  exact Filter.Tendsto.neBot hLeftWithin


/-- Dense-side infimum and supremum recover the right and left limits in `eq:Dpm`. -/
theorem forward_correction_envelopes
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ω : WeightEnvironment) (ξ : Direction) (x : Lattice)
    (hDdense : Dense D) (left right : Direction)
    (hRightEnd : faceRightCoordinate g ξ = directionCoordinate right)
    (hLeftEnd : faceLeftCoordinate g ξ = directionCoordinate left)
    (hRightFieldLimit :
      Tendsto (fun ζ => busemannBranch P ζ true ω (x + e₁) (x + e₂))
        (𝓝[{ζ : Direction | directionCoordinate right < directionCoordinate ζ}] right)
        (𝓝 (P.plus right ω (x + e₁) (x + e₂))))
    (hRightEndpointEq : P.plus right ω (x + e₁) (x + e₂) =
      P.plus ξ ω (x + e₁) (x + e₂))
    (hLeftFieldLimit :
      Tendsto (fun ζ => busemannBranch P ζ false ω (x + e₁) (x + e₂))
        (𝓝[{ζ : Direction | directionCoordinate ζ < directionCoordinate left}] left)
        (𝓝 (P.minus left ω (x + e₁) (x + e₂))))
    (hLeftEndpointEq : P.minus left ω (x + e₁) (x + e₂) =
      P.minus ξ ω (x + e₁) (x + e₂))
    (hPlusMono : ∀ ζ η : Direction, directionCoordinate ζ < directionCoordinate η →
      branchDiagonalCorrection P x ζ true ω ≤ branchDiagonalCorrection P x η true ω)
    (hMinusMono : ∀ ζ η : Direction, directionCoordinate ζ < directionCoordinate η →
      branchDiagonalCorrection P x ζ false ω ≤ branchDiagonalCorrection P x η false ω)
    (hDenseCorrection : ∀ ζ ∈ D,
      denseCorrection x ζ ω = branchDiagonalCorrection P x ζ true ω ∧
      denseCorrection x ζ ω = branchDiagonalCorrection P x ζ false ω) :
    boundedInfOrZero {r | ∃ ζ ∈ D,
      faceRightCoordinate g ξ < directionCoordinate ζ ∧ r = denseCorrection x ζ ω} =
        branchDiagonalCorrection P x ξ true ω ∧
    boundedSupOrZero {r | ∃ ζ ∈ D,
      directionCoordinate ζ < faceLeftCoordinate g ξ ∧ r = denseCorrection x ζ ω} =
        branchDiagonalCorrection P x ξ false ω := by
  classical
  have hDcoordinate : Dense (directionCoordinateHomeomorph '' D) :=
    (directionCoordinateHomeomorph.isDenseEmbedding.dense_image).2 hDdense
  have hRightDiagonalLimit :
      Tendsto (fun ζ => branchDiagonalCorrection P x ζ true ω)
        (𝓝[{ζ : Direction | directionCoordinate right < directionCoordinate ζ}] right)
        (𝓝 (branchDiagonalCorrection P x ξ true ω)) := by
    have hShifted := hRightFieldLimit.sub_const (ω (x + e₁) - ω (x + e₂))
    simpa [branchDiagonalCorrection, busemannBranch, hRightEndpointEq] using hShifted
  have hLeftDiagonalLimit :
      Tendsto (fun ζ => branchDiagonalCorrection P x ζ false ω)
        (𝓝[{ζ : Direction | directionCoordinate ζ < directionCoordinate left}] left)
        (𝓝 (branchDiagonalCorrection P x ξ false ω)) := by
    have hShifted := hLeftFieldLimit.sub_const (ω (x + e₁) - ω (x + e₂))
    simpa [branchDiagonalCorrection, busemannBranch, hLeftEndpointEq] using hShifted
  have hRightEnvelope :
      boundedInfOrZero {r | ∃ ζ ∈ D,
        faceRightCoordinate g ξ < directionCoordinate ζ ∧ r = denseCorrection x ζ ω} =
        branchDiagonalCorrection P x ξ true ω := by
    let S : Set ℝ := {r | ∃ ζ ∈ D,
      faceRightCoordinate g ξ < directionCoordinate ζ ∧ r = denseCorrection x ζ ω}
    change boundedInfOrZero S = branchDiagonalCorrection P x ξ true ω
    have hTargetAtRight :
        branchDiagonalCorrection P x ξ true ω = branchDiagonalCorrection P x right true ω := by
      simp [branchDiagonalCorrection, busemannBranch, hRightEndpointEq]
    have hBound : ∀ r ∈ S, branchDiagonalCorrection P x ξ true ω ≤ r := by
      rintro r ⟨ζ, hζ, hcut, rfl⟩
      have hcoord : directionCoordinate right < directionCoordinate ζ := by
        rw [← hRightEnd]
        exact hcut
      calc
        branchDiagonalCorrection P x ξ true ω = branchDiagonalCorrection P x right true ω :=
          hTargetAtRight
        _ ≤ branchDiagonalCorrection P x ζ true ω := hPlusMono right ζ hcoord
        _ = denseCorrection x ζ ω := (hDenseCorrection ζ hζ).1.symm
    have hNonempty : S.Nonempty := by
      let u : Set.Ioo (0 : ℝ) 1 := directionCoordinateHomeomorph right
      let v : Set.Ioo (0 : ℝ) 1 := ⟨(u.val + 1) / 2, by
        constructor <;> linarith [u.property.1, u.property.2]⟩
      have huv : u < v := by
        change u.val < v.val
        dsimp [v]
        linarith [u.property.2]
      obtain ⟨q, hq, huq, _⟩ := hDcoordinate.exists_between huv
      rcases hq with ⟨ζ, hζ, hq⟩
      have hcut : faceRightCoordinate g ξ < directionCoordinate ζ := by
        rw [hRightEnd]
        have hchart : directionCoordinateHomeomorph right < directionCoordinateHomeomorph ζ := by
          rw [hq]
          exact huq
        exact_mod_cast hchart
      exact ⟨denseCorrection x ζ ω, ⟨ζ, hζ, hcut, rfl⟩⟩
    have hBounded : BddBelow S := ⟨branchDiagonalCorrection P x ξ true ω, hBound⟩
    have hInf : boundedInfOrZero S = sInf S := by
      simp [boundedInfOrZero, hNonempty, hBounded]
    have hApprox : ∀ a, branchDiagonalCorrection P x ξ true ω < a →
        ∃ r ∈ S, r < a := by
      intro a ha
      have : NeBot (𝓝[{ζ : Direction | directionCoordinate right <
        directionCoordinate ζ}] right) :=
        direction_coordinate_right_neBot right
      have hValues := hRightDiagonalLimit.eventually (Iio_mem_nhds ha)
      have hRay : ∀ᶠ ζ in 𝓝[{ζ : Direction | directionCoordinate right <
        directionCoordinate ζ}] right,
          directionCoordinate right < directionCoordinate ζ := eventually_mem_nhdsWithin
      obtain ⟨η, hη⟩ := (hRay.and hValues).exists
      rcases hη with ⟨hηRay, hηValue⟩
      have hbetween : directionCoordinateHomeomorph right < directionCoordinateHomeomorph η := by
        exact_mod_cast hηRay
      obtain ⟨q, hq, hbetweenLeft, hbetweenRight⟩ := hDcoordinate.exists_between hbetween
      rcases hq with ⟨ζ, hζ, hq⟩
      have hcoordLeft : directionCoordinate right < directionCoordinate ζ := by
        have hchart : directionCoordinateHomeomorph right < directionCoordinateHomeomorph ζ := by
          rw [hq]
          exact hbetweenLeft
        exact_mod_cast hchart
      have hcoordRight : directionCoordinate ζ < directionCoordinate η := by
        have hchart : directionCoordinateHomeomorph ζ < directionCoordinateHomeomorph η := by
          rw [hq]
          exact hbetweenRight
        exact_mod_cast hchart
      have hcut : faceRightCoordinate g ξ < directionCoordinate ζ := by
        rwa [hRightEnd]
      refine ⟨denseCorrection x ζ ω, ⟨ζ, hζ, hcut, rfl⟩, ?_⟩
      rw [(hDenseCorrection ζ hζ).1]
      exact lt_of_le_of_lt (hPlusMono ζ η hcoordRight) hηValue
    rw [hInf]
    exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt hNonempty hBound hApprox
  have hLeftEnvelope :
      boundedSupOrZero {r | ∃ ζ ∈ D,
        directionCoordinate ζ < faceLeftCoordinate g ξ ∧ r = denseCorrection x ζ ω} =
        branchDiagonalCorrection P x ξ false ω := by
    let S : Set ℝ := {r | ∃ ζ ∈ D,
      directionCoordinate ζ < faceLeftCoordinate g ξ ∧ r = denseCorrection x ζ ω}
    change boundedSupOrZero S = branchDiagonalCorrection P x ξ false ω
    have hTargetAtLeft :
        branchDiagonalCorrection P x ξ false ω = branchDiagonalCorrection P x left false ω := by
      simp [branchDiagonalCorrection, busemannBranch, hLeftEndpointEq]
    have hBound : ∀ r ∈ S, r ≤ branchDiagonalCorrection P x ξ false ω := by
      rintro r ⟨ζ, hζ, hcut, rfl⟩
      have hcoord : directionCoordinate ζ < directionCoordinate left := by
        rw [← hLeftEnd]
        exact hcut
      calc
        denseCorrection x ζ ω = branchDiagonalCorrection P x ζ false ω :=
          (hDenseCorrection ζ hζ).2
        _ ≤ branchDiagonalCorrection P x left false ω := hMinusMono ζ left hcoord
        _ = branchDiagonalCorrection P x ξ false ω := hTargetAtLeft.symm
    have hNonempty : S.Nonempty := by
      let v : Set.Ioo (0 : ℝ) 1 := directionCoordinateHomeomorph left
      let u : Set.Ioo (0 : ℝ) 1 := ⟨v.val / 2, by
        constructor <;> linarith [v.property.1, v.property.2]⟩
      have huv : u < v := by
        change u.val < v.val
        dsimp [u]
        linarith [v.property.1]
      obtain ⟨q, hq, _huq, hqv⟩ := hDcoordinate.exists_between huv
      rcases hq with ⟨ζ, hζ, hq⟩
      have hcut : directionCoordinate ζ < faceLeftCoordinate g ξ := by
        rw [hLeftEnd]
        have hchart : directionCoordinateHomeomorph ζ < directionCoordinateHomeomorph left := by
          rw [hq]
          exact hqv
        exact_mod_cast hchart
      exact ⟨denseCorrection x ζ ω, ⟨ζ, hζ, hcut, rfl⟩⟩
    have hBounded : BddAbove S := ⟨branchDiagonalCorrection P x ξ false ω, hBound⟩
    have hSup : boundedSupOrZero S = sSup S := by
      simp [boundedSupOrZero, hNonempty, hBounded]
    have hApprox : ∀ a, a < branchDiagonalCorrection P x ξ false ω →
        ∃ r ∈ S, a < r := by
      intro a ha
      have : NeBot (𝓝[{ζ : Direction | directionCoordinate ζ < directionCoordinate left}] left) :=
        direction_coordinate_left_neBot left
      have hValues := hLeftDiagonalLimit.eventually (Ioi_mem_nhds ha)
      have hRay : ∀ᶠ ζ in 𝓝[{ζ : Direction | directionCoordinate ζ <
        directionCoordinate left}] left,
          directionCoordinate ζ < directionCoordinate left := eventually_mem_nhdsWithin
      obtain ⟨η, hη⟩ := (hValues.and hRay).exists
      rcases hη with ⟨hηValue, hηRay⟩
      have hbetween : directionCoordinateHomeomorph η < directionCoordinateHomeomorph left := by
        exact_mod_cast hηRay
      obtain ⟨q, hq, hbetweenLeft, hbetweenRight⟩ := hDcoordinate.exists_between hbetween
      rcases hq with ⟨ζ, hζ, hq⟩
      have hcoordLeft : directionCoordinate η < directionCoordinate ζ := by
        have hchart : directionCoordinateHomeomorph η < directionCoordinateHomeomorph ζ := by
          rw [hq]
          exact hbetweenLeft
        exact_mod_cast hchart
      have hcoordRight : directionCoordinate ζ < directionCoordinate left := by
        have hchart : directionCoordinateHomeomorph ζ < directionCoordinateHomeomorph left := by
          rw [hq]
          exact hbetweenRight
        exact_mod_cast hchart
      have hcut : directionCoordinate ζ < faceLeftCoordinate g ξ := by
        rwa [hLeftEnd]
      refine ⟨denseCorrection x ζ ω, ⟨ζ, hζ, hcut, rfl⟩, ?_⟩
      rw [(hDenseCorrection ζ hζ).2]
      exact lt_of_lt_of_le hηValue (hMinusMono η ζ hcoordLeft)
    rw [hSup]
    exact csSup_eq_of_forall_le_of_forall_lt_exists_gt hNonempty hBound hApprox
  exact ⟨hRightEnvelope, hLeftEnvelope⟩


end LPP.NoThreeGeodesics
