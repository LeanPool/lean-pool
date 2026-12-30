/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Data.Set.Pairwise.Basic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIntervals
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionTiltProperties
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport

/-!
# Intervals and separation of gradient faces

Gradient faces are compact interior intervals, and equal gradient fibers coincide. Strict
southeast order of their tilts is equivalent to strict separation of their endpoints. This
supports Lemma 3.2(b) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.NoThreeGeodesics

/-- Every gradient face is a compact interval; equal fibers coincide, and strict southeast tilt
order is exactly strict separation of their endpoints (Lemma 3.2(b), `eq:face-ends`). -/
theorem Proof.gFace_interval_and_separation
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∃ left right : Direction → Direction,
      (∀ ξ : Direction,
        IsCompact (𝒰[g, ξ]) ∧
          𝒰[g, ξ] =
            {ζ | (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1} ∧
          (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1) ∧
      (∀ ξ ζ : Direction,
        𝒰[g, ξ] = 𝒰[g, ζ] ∨ Disjoint (𝒰[g, ξ]) (𝒰[g, ζ])) ∧
      (∀ ξ ζ : Direction,
        (((directionTilt g ξ).1 ≤ (directionTilt g ζ).1 ∧
            (directionTilt g ζ).2 ≤ (directionTilt g ξ).2) ∧
          directionTilt g ξ ≠ directionTilt g ζ) ↔
        (right ξ).val.1 < (left ζ).val.1) := by
  -- Transfer the positive and negative moment assumptions to compact face endpoints.
  have hMoment := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  obtain ⟨faceLeft, faceRight, hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hMoment g hShape
  -- Use coordinate order and strictness for the shape gradient.
  have hTilt := Proof.directionTilt_continuous_and_ordered μ hμ hneg hpos g hShape
  have hBounds (ξ : Direction) :
      (faceLeft ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (faceRight ξ).val.1 := by
    have hSelf : ξ ∈ 𝒰[g, ξ] := by
      change shapeGradient g ξ = shapeGradient g ξ
      rfl
    exact (hInterval ξ ξ).mp hSelf
  have hLeftMem (ξ : Direction) : faceLeft ξ ∈ 𝒰[g, ξ] := by
    apply (hInterval ξ (faceLeft ξ)).mpr
    exact ⟨le_rfl, le_trans (hBounds ξ).1 (hBounds ξ).2⟩
  have hRightMem (ξ : Direction) : faceRight ξ ∈ 𝒰[g, ξ] := by
    apply (hInterval ξ (faceRight ξ)).mpr
    exact ⟨le_trans (hBounds ξ).1 (hBounds ξ).2, le_rfl⟩
  have hTiltEqOfMem {ξ η : Direction} (hη : η ∈ 𝒰[g, ξ]) :
      directionTilt g η = directionTilt g ξ := by
    change shapeGradient g η = shapeGradient g ξ at hη
    simp only [directionTilt, hη]
  -- Equal tilts give equal whole gradients, so their gradient fibers coincide.
  have hFaceEqOfTilt (ξ ζ : Direction)
      (htilt : directionTilt g ξ = directionTilt g ζ) :
      𝒰[g, ξ] = 𝒰[g, ζ] := by
    have hGradient := (directionTilt_eq_iff_shapeGradient_eq g ξ ζ).mp htilt
    ext η
    change shapeGradient g η = shapeGradient g ξ ↔
      shapeGradient g η = shapeGradient g ζ
    constructor
    · intro hη
      exact hη.trans hGradient
    · intro hη
      exact hη.trans hGradient.symm
  refine ⟨faceLeft, faceRight, ?_, ?_, ?_⟩
  · intro ξ
    refine ⟨hCompact ξ, ?_, hBounds ξ⟩
    ext ζ
    exact hInterval ξ ζ
  · intro ξ ζ
    by_cases htilt : directionTilt g ξ = directionTilt g ζ
    · exact Or.inl (hFaceEqOfTilt ξ ζ htilt)
    · apply Or.inr
      have hGradientNe : shapeGradient g ξ ≠ shapeGradient g ζ := by
        intro hGradient
        apply htilt
        simp only [directionTilt, hGradient]
      have hFiberDisjoint :=
        (pairwise_disjoint_fiber (shapeGradient g)) hGradientNe
      simpa only [Set.disjoint_left, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_ofPred_eq, gFace] using hFiberDisjoint
  · intro ξ ζ
    constructor
    · rintro ⟨⟨hfirst, hsecond⟩, hne⟩
      have hStrict := hTilt.2.2 ξ ζ hfirst hsecond hne
      apply lt_of_not_ge
      intro hOverlap
      have hOverlapTilt := hTilt.2.1 (faceLeft ζ) (faceRight ξ) hOverlap
      have hLeftTilt := hTiltEqOfMem (hLeftMem ζ)
      have hRightTilt := hTiltEqOfMem (hRightMem ξ)
      have hReverseFirst : (directionTilt g ζ).1 ≤ (directionTilt g ξ).1 := by
        calc
          (directionTilt g ζ).1 = (directionTilt g (faceLeft ζ)).1 :=
            congrArg Prod.fst hLeftTilt.symm
          _ ≤ (directionTilt g (faceRight ξ)).1 := hOverlapTilt.1
          _ = (directionTilt g ξ).1 := congrArg Prod.fst hRightTilt
      exact (not_le_of_gt hStrict.1) hReverseFirst
    · intro hSeparated
      have hDirectionOrder : ξ.val.1 ≤ ζ.val.1 :=
        le_trans (hBounds ξ).2 (le_trans (le_of_lt hSeparated) (hBounds ζ).1)
      have hOrderedTilt := hTilt.2.1 ξ ζ hDirectionOrder
      have hne : directionTilt g ξ ≠ directionTilt g ζ := by
        intro hEqual
        have hSameFace := hFaceEqOfTilt ξ ζ hEqual
        have hLeftInξ : faceLeft ζ ∈ 𝒰[g, ξ] := by
          rw [hSameFace]
          exact hLeftMem ζ
        have hLeftBounds := (hInterval ξ (faceLeft ζ)).mp hLeftInξ
        exact (not_lt_of_ge hLeftBounds.2) hSeparated
      exact ⟨hOrderedTilt, hne⟩

end LPP.NoThreeGeodesics
