/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIndexedProcess
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.DirectionalLimits
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts

/-!
# One-sided process limits at face endpoints

Both process branches have the prescribed directional limits at the endpoints of every gradient
face. The conclusions hold on one event of probability one, as in Theorem 3.5(c) of *Geodesics
with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/--
Theorem 3.5(c), `eq:bus-cont`, `eq:face-ends`: a canonical process has a measurable full subset
of its event on which both directional limits hold at face endpoints. The process keeps its
original representatives.
-/
theorem exists_process_directional_limits
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment, ∃ left right : Direction → Direction,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧ E ⊆ P.event ∧
      (∀ ξ : Direction,
        gFace g ξ =
          {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
        (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1) ∧
      (∀ ω ∈ E, ∀ (ξ : Direction) (plus : Bool) (x y : Lattice),
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x y)
          (nhdsWithin (right ξ)
            {ζ : Direction | (right ξ).val.1 < ζ.val.1})
          (𝓝 (P.plus (right ξ) ω x y)) ∧
        P.plus (right ξ) ω x y = P.plus ξ ω x y ∧
        Tendsto (fun ζ : Direction => busemannBranch P ζ plus ω x y)
          (nhdsWithin (left ξ)
            {ζ : Direction | ζ.val.1 < (left ξ).val.1})
          (𝓝 (P.minus (left ξ) ω x y)) ∧
        P.minus (left ξ) ω x y = P.minus ξ ω x y) := by
  classical
  -- Face geometry supplies actual endpoint directions for the given shape.
  obtain ⟨faceLeft, faceRight, hFace, _hDisjoint, _hSeparation⟩ :=
    Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
  have hMoment : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  -- The canonical process already has a common directional-limit event.
  rcases P.canonical.1 with
    ⟨hBranchAgreement, _hClass, _hMean, _hWithin, _hCross, hOneSidedLimits⟩
  obtain ⟨ι, hι, hLimitEvent⟩ :=
    GeodesicGeometry.exists_canonical_directional_limits_event
      μ hμ hMoment g.val hShape P.minusTiltField P.plusTiltField
      hBranchAgreement hOneSidedLimits
  obtain ⟨C, hCMeasurable, hCFull, hLeftLimit, hRightLimit⟩ := hLimitEvent
  -- The canonical direction index and the given index encode the same gradient.
  have hIndex (ξ : Direction) (supportRight : Bool) : ι ξ supportRight = P.tilt ξ := by
    apply Subtype.ext
    calc
      (ι ξ supportRight).val =
          (GeodesicGeometry.oneSidedSupportTilt μ g.val hShape ξ supportRight).val :=
            hι ξ supportRight
      _ = directionTilt g ξ :=
        oneSidedSupportTilt_val_eq_directionTilt μ g hShape ξ supportRight
      _ = (P.tilt ξ).val := (P.tilt_eq ξ).symm
  let E : Set WeightEnvironment := C ∩ P.event
  have hEMeasurable : MeasurableSet E := hCMeasurable.inter P.measurable_event
  have hCAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ C := by
    exact (mem_ae_iff_prob_eq_one hCMeasurable).2
      (by simpa only [weightLaw] using hCFull)
  have hEFull : weightLaw μ E = 1 :=
    (Measure.measure_inter_eq_of_ae hCAE).trans P.full_event
  have hLeftFace (ξ : Direction) : faceLeft ξ ∈ gFace g ξ := by
    rw [(hFace ξ).2.1]
    exact ⟨le_rfl, (hFace ξ).2.2.1.trans (hFace ξ).2.2.2⟩
  have hRightFace (ξ : Direction) : faceRight ξ ∈ gFace g ξ := by
    rw [(hFace ξ).2.1]
    exact ⟨(hFace ξ).2.2.1.trans (hFace ξ).2.2.2, le_rfl⟩
  -- Reindex the canonical directional fields by the given representatives.
  have hBranchEq (ω : WeightEnvironment) (hω : ω ∈ P.event)
      (ζ : Direction) (plusBranch : Bool) (x y : Lattice) :
      busemannBranch P ζ plusBranch ω x y =
        GeodesicGeometry.directionalBusemannField P.minusTiltField
          P.plusTiltField ι ζ plusBranch x y ω := by
    cases plusBranch with
    | false =>
        change P.minus ζ ω x y = P.minusTiltField (ι ζ false) x y ω
        rw [hIndex ζ false]
        exact (P.canonical_on_event ω hω ζ x y).1
    | true =>
        change P.plus ζ ω x y = P.plusTiltField (ι ζ true) x y ω
        rw [hIndex ζ true]
        exact (P.canonical_on_event ω hω ζ x y).2
  have hMinusTarget (ω : WeightEnvironment) (hω : ω ∈ P.event)
      (ξ : Direction) (x y : Lattice) :
      GeodesicGeometry.directionalBusemannField P.minusTiltField
          P.plusTiltField ι ξ false x y ω = P.minus ξ ω x y := by
    change P.minusTiltField (ι ξ false) x y ω = P.minus ξ ω x y
    rw [hIndex ξ false]
    exact (P.canonical_on_event ω hω ξ x y).1.symm
  have hPlusTarget (ω : WeightEnvironment) (hω : ω ∈ P.event)
      (ξ : Direction) (x y : Lattice) :
      GeodesicGeometry.directionalBusemannField P.minusTiltField
          P.plusTiltField ι ξ true x y ω = P.plus ξ ω x y := by
    change P.plusTiltField (ι ξ true) x y ω = P.plus ξ ω x y
    rw [hIndex ξ true]
    exact (P.canonical_on_event ω hω ξ x y).2.symm
  refine ⟨E, faceLeft, faceRight, hEMeasurable, hEFull, ?_, ?_, ?_⟩
  · exact Set.inter_subset_right
  · intro ξ
    exact ⟨(hFace ξ).2.1, (hFace ξ).2.2⟩
  · intro ω hω ξ plusBranch x y
    have hC : ω ∈ C := hω.1
    have hP : ω ∈ P.event := hω.2
    have hRightSource :
        (fun ζ : Direction => busemannBranch P ζ plusBranch ω x y) =
          fun ζ => GeodesicGeometry.directionalBusemannField P.minusTiltField
            P.plusTiltField ι ζ plusBranch x y ω := by
      funext ζ
      exact hBranchEq ω hP ζ plusBranch x y
    have hLeftSource := hRightSource
    have hRightEndpoint := hRightLimit ω hC (faceRight ξ) plusBranch x y
    have hLeftEndpoint := hLeftLimit ω hC (faceLeft ξ) plusBranch x y
    have hRightTarget := hPlusTarget ω hP (faceRight ξ) x y
    have hLeftTarget := hMinusTarget ω hP (faceLeft ξ) x y
    have hFaceValuesRight := busemann_branches_constant_on_face P ω hP ξ (faceRight ξ)
      (hRightFace ξ)
    have hFaceValuesLeft := busemann_branches_constant_on_face P ω hP ξ (faceLeft ξ) (hLeftFace ξ)
    refine ⟨?_, congrFun (congrFun hFaceValuesRight.2.symm x) y,
      ?_, congrFun (congrFun hFaceValuesLeft.1.symm x) y⟩
    · have hRightEndpoint' := hRightEndpoint
      rw [← hRightSource] at hRightEndpoint'
      rw [hRightTarget] at hRightEndpoint'
      exact hRightEndpoint'
    · have hLeftEndpoint' := hLeftEndpoint
      rw [← hLeftSource] at hLeftEndpoint'
      rw [hLeftTarget] at hLeftEndpoint'
      exact hLeftEndpoint'

end LPP.NoThreeGeodesics
