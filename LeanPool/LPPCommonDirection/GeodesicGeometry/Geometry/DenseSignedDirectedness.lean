/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CountableExtremeTiltGaps
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.RayFaceIntervalBounds
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedPathOrder
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeEndpointContinuity

/-!
# Extending directedness from a dense family

Horizontal order bounds a selected signed ray between rays from nearby reference directions.
Continuity of support-face endpoints then gives directedness in every direction for Theorem
A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory Set LPPDifferentiability LPP.Busemann
open scoped NNReal Topology

namespace LPP.GeodesicGeometry

private theorem signed_path_start_and_ray
    (B : Lattice → Lattice → ℝ) (sign : Bool) (x : Lattice) :
    signedCocyclePath B sign x 0 = x ∧
      IsUpRightRay (signedCocyclePath B sign x) := by
  constructor
  · rw [signedCocyclePath_eq_iterate]
    rfl
  · intro n
    rw [signedCocyclePath_eq_iterate, signedCocyclePath_eq_iterate,
      Function.iterate_succ_apply']
    exact signedCocycleSuccessor_step B sign _

/-- The dense reference directions and the distinct-extreme-tilt directions form a
countable set, as used in the proof of Theorem 4.3 of arXiv:1510.00860v1.
This supports Theorem A.4(a) of arXiv:1908.09040v3. -/
theorem signed_reference_directions_countable
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (D : ℕ → InteriorDirection) :
    (range D ∪ exceptionalExtremeTiltDirections μ g hShape).Countable := by
  exact (countable_range D).union
    (exceptionalExtremeTiltDirections_countable μ g hShape)

/-- Increasing the direction orders selected paths with the same sign and tie rule.
This is the path comparison (2.13) of arXiv:1908.09040v3, used in Theorem A.4(a). -/
theorem signedCocyclePath_fst_mono_of_direction_lt
    (B : InteriorDirection → Bool → Lattice → Lattice → ℝ)
    (hSignOrder : ∀ (ξ : InteriorDirection) (z : Lattice),
      B ξ true z (z + (1, 0)) ≤ B ξ false z (z + (1, 0)) ∧
        B ξ false z (z + (0, 1)) ≤ B ξ true z (z + (0, 1)))
    (hDirectionOrder : ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ z : Lattice,
        B ζ false z (z + (1, 0)) ≤ B ξ true z (z + (1, 0)) ∧
          B ξ true z (z + (0, 1)) ≤ B ζ false z (z + (0, 1)))
    (ξ ζ : InteriorDirection) (hξζ : ξ.val.1 < ζ.val.1)
    (sign : Bool) (x : Lattice) (n : ℕ) :
    (signedCocyclePath (B ξ sign) sign x n).1 ≤
      (signedCocyclePath (B ζ sign) sign x n).1 := by
  -- Combine within-direction and cross-direction edge orders for one tie rule.
  have hEast : ∀ z, B ζ sign z (z + (1, 0)) ≤ B ξ sign z (z + (1, 0)) := by
    intro z
    cases sign with
    | false => exact (hDirectionOrder ξ ζ hξζ z).1.trans (hSignOrder ξ z).1
    | true => exact (hSignOrder ζ z).1.trans (hDirectionOrder ξ ζ hξζ z).1
  have hNorth : ∀ z, B ξ sign z (z + (0, 1)) ≤ B ζ sign z (z + (0, 1)) := by
    intro z
    cases sign with
    | false => exact (hSignOrder ξ z).2.trans (hDirectionOrder ξ ζ hξζ z).2
    | true => exact (hDirectionOrder ξ ζ hξζ z).2.trans (hSignOrder ζ z).2
  exact signedCocyclePath_fst_mono_same_level
    (B ξ sign) (B ζ sign) sign hEast hNorth x x rfl le_rfl n

/-- Theorem A.4(a) of arXiv:1908.09040v3, following Theorem 4.3 of
arXiv:1510.00860v1.

Directedness into the corresponding support face at a dense sequence and at
all directions with distinct extreme tilts implies directedness everywhere.
The argument applies separately to the two tie rules and uses the outward
continuity of the support-face endpoints. -/
theorem isDirectedInto_signedCocyclePath_of_dense
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (B : InteriorDirection → Bool → Lattice → Lattice → ℝ)
    (hSignOrder : ∀ (ξ : InteriorDirection) (z : Lattice),
      B ξ true z (z + (1, 0)) ≤ B ξ false z (z + (1, 0)) ∧
        B ξ false z (z + (0, 1)) ≤ B ξ true z (z + (0, 1)))
    (hDirectionOrder : ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 →
      ∀ z : Lattice,
        B ζ false z (z + (1, 0)) ≤ B ξ true z (z + (1, 0)) ∧
          B ξ true z (z + (0, 1)) ≤ B ζ false z (z + (0, 1)))
    (left right : InteriorDirection → InteriorDirection)
    (hInterval : ∀ ξ η : InteriorDirection,
      η ∈ supportFacesUnion g (oneSidedSupportTilt μ g hShape ξ false)
        (oneSidedSupportTilt μ g hShape ξ true) ↔
          (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (D : ℕ → InteriorDirection) (hDense : DenseRange D)
    (hSample : ∀ ξ ∈ range D ∪ exceptionalExtremeTiltDirections μ g hShape,
      ∀ (sign : Bool) (x : Lattice),
        IsDirectedInto (signedCocyclePath (B ξ sign) sign x)
          (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ sign))) :
    ∀ (x : Lattice) (ξ : InteriorDirection) (sign : Bool),
      IsDirectedInto (signedCocyclePath (B ξ sign) sign x)
        (Subtype.val '' supportFace g (oneSidedSupportTilt μ g hShape ξ sign)) := by
  intro x ξ sign
  classical
  let tilt := oneSidedSupportTilt μ g hShape
  let U := fun ζ => supportFacesUnion g (tilt ζ false) (tilt ζ true)
  let π := fun ζ => signedCocyclePath (B ζ sign) sign x
  let a := fun ζ n => (((π ζ n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)
  -- Reference directions already have their own-face directedness.
  by_cases hReference : ξ ∈ range D ∪ exceptionalExtremeTiltDirections μ g hShape
  · exact hSample ξ hReference sign x
  have hNotExceptional : ξ ∉ exceptionalExtremeTiltDirections μ g hShape :=
    fun hξ => hReference (Or.inr hξ)
  have hExtreme := oneSidedSupportTilt_supports_and_extreme μ g hShape
  have hPath (ζ : InteriorDirection) := signed_path_start_and_ray (B ζ sign) sign x
  -- Select strictly sided dense directions converging to the target.
  obtain ⟨iLeft, iRight, hLeftSide, hRightSide, hLeftLim, hRightLim⟩ :=
    exists_dense_directions_from_both_sides D hDense ξ
  have hSampleBounds (k : ℕ) :
      ((left (D k)).val.1 : ℝ) ≤ liminf (a (D k)) atTop ∧
        limsup (a (D k)) atTop ≤ ((right (D k)).val.1 : ℝ) := by
    have hDirected := hSample (D k) (Or.inl (mem_range_self k)) sign x
    have hUnionDirected : IsDirectedInto (π (D k)) (Subtype.val '' U (D k)) := by
      intro η hη
      apply Set.image_mono (Set.image_mono ?_) (hDirected η hη)
      intro ζ hζ
      cases sign with
      | false => exact Or.inl hζ
      | true => exact Or.inr hζ
    apply horizontal_ratio_bounds_of_isDirectedInto x (π (D k))
      (hPath (D k)).1 (hPath (D k)).2 (U (D k)) (left (D k)) (right (D k))
      _ hUnionDirected
    intro η hη
    have hηBounds := (hInterval (D k) η).1 hη
    exact ⟨by exact_mod_cast hηBounds.1, by exact_mod_cast hηBounds.2⟩
  -- Same-tie order sandwiches the target ratios between the sampled ratios.
  have hLeftBound (k : ℕ) :
      ((left (D (iLeft k))).val.1 : ℝ) ≤ liminf (a ξ) atTop := by
    have hOrder := horizontal_ratio_limits_mono x (π (D (iLeft k))) (π ξ)
      (hPath _).1 (hPath _).2 (hPath _).1 (hPath _).2
      (signedCocyclePath_fst_mono_of_direction_lt B hSignOrder hDirectionOrder
        _ _ (hLeftSide k) sign x)
    exact (hSampleBounds (iLeft k)).1.trans hOrder.1
  have hRightBound (k : ℕ) :
      limsup (a ξ) atTop ≤ ((right (D (iRight k))).val.1 : ℝ) := by
    have hOrder := horizontal_ratio_limits_mono x (π ξ) (π (D (iRight k)))
      (hPath _).1 (hPath _).2 (hPath _).1 (hPath _).2
      (signedCocyclePath_fst_mono_of_direction_lt B hSignOrder hDirectionOrder
        _ _ (hRightSide k) sign x)
    exact hOrder.2.trans (hSampleBounds (iRight k)).2
  -- Outward endpoint continuity passes the sandwich to the target interval.
  have hLeftEndpoint := tendsto_leftEndpoint_of_tendsto_from_left
    g hShape.1 hShape.2.2.1 hShape.2.1 (fun ζ => tilt ζ false) (fun ζ => tilt ζ true)
    left right hExtreme hInterval ξ (fun k => D (iLeft k)) hLeftLim
    (fun k => (hLeftSide k).le)
  have hRightEndpoint := tendsto_rightEndpoint_of_tendsto_from_right
    g hShape.1 hShape.2.2.1 hShape.2.1 (fun ζ => tilt ζ false) (fun ζ => tilt ζ true)
    left right hExtreme hInterval ξ (fun k => D (iRight k)) hRightLim
    (fun k => (hRightSide k).le)
  have hcoord : Continuous (fun ζ : InteriorDirection => (ζ.val.1 : ℝ)) := by fun_prop
  have hBounds : ((left ξ).val.1 : ℝ) ≤ liminf (a ξ) atTop ∧
      limsup (a ξ) atTop ≤ ((right ξ).val.1 : ℝ) :=
    ⟨le_of_tendsto' ((hcoord.tendsto _).comp hLeftEndpoint) hLeftBound,
      ge_of_tendsto' ((hcoord.tendsto _).comp hRightEndpoint) hRightBound⟩
  have hUnionDirected : IsDirectedInto (π ξ) (Subtype.val '' U ξ) :=
    isDirectedInto_of_horizontal_ratio_bounds x (π ξ) (hPath ξ).1 (hPath ξ).2
      (U ξ) (left ξ) (right ξ) (hInterval ξ) hBounds
  -- Outside the exceptional set the two deterministic faces coincide.
  have hTilts : tilt ξ false = tilt ξ true :=
    oneSidedSupportTilts_eq_of_not_exceptional μ g hShape ξ hNotExceptional
  have hUnion : U ξ = supportFace g (tilt ξ sign) := by
    cases sign <;> simp only [U, supportFacesUnion, hTilts, union_self]
  rw [hUnion] at hUnionDirected
  exact hUnionDirected

end LPP.GeodesicGeometry
