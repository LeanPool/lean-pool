/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionSupportFaces
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsSemiInfiniteGeodesic
public import LeanPool.LPPCommonDirection.Busemann.Geometry.OrdinaryGeodesicInterior
public import Mathlib.Analysis.Convex.Function

/-!
# Unique directions under strict concavity

Strict concavity makes each direction-support set a singleton. A ray directed into that set has
a normalized limit, giving the implication in Theorem A.4(d) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann LPP.GeodesicGeometry
open scoped Topology

namespace LPP.GeodesicGeometry

private def supportObjective (g : Quadrant → ℝ) (h : SupportTilt g)
    (z : ℝ × ℝ) : ℝ :=
  quadrantExtension g z + (h.val.1 * z.1 + h.val.2 * z.2)

private theorem supportObjective_isMaxOn
    (g : Quadrant → ℝ) (ξ : InteriorDirection) (h : SupportTilt g)
    (hξ : SupportsAt g ξ h.val) :
    IsMaxOn (supportObjective g h) (quadrantInclusion '' closedUnitDirections)
      (quadrantInclusion ξ.val) := by
  rw [isMaxOn_iff]
  intro z hz
  rcases hz with ⟨q, hq, rfl⟩
  -- The support inequality says the affine-adjusted shape is maximal at ξ.
  have hsupp := hξ q
  change (-h.val.1) * ((ξ.val.1 : ℝ) - (q.1 : ℝ)) +
      (-h.val.2) * ((ξ.val.2 : ℝ) - (q.2 : ℝ)) ≤ g ξ.val - g q at hsupp
  simp only [supportObjective, quadrantExtension_quadrantInclusion]
  simp only [quadrantInclusion]
  nlinarith

private theorem supportFace_eq_singleton_of_strictConcavity
    (g : Quadrant → ℝ)
    (hstrict : StrictConcaveOn ℝ (quadrantInclusion '' closedUnitDirections)
      (quadrantExtension g))
    (ξ : InteriorDirection) (h : SupportTilt g)
    (hξ : SupportsAt g ξ h.val) :
    supportFace g h = {ξ} := by
  -- Adding a linear functional preserves strict concavity on the direction set.
  have hlinear : ConcaveOn ℝ (quadrantInclusion '' closedUnitDirections)
      (fun z : ℝ × ℝ => h.val.1 * z.1 + h.val.2 * z.2) := by
    refine ⟨hstrict.1, ?_⟩
    intro x hx y hy a b ha hb hab
    change a * (h.val.1 * x.1 + h.val.2 * x.2) +
        b * (h.val.1 * y.1 + h.val.2 * y.2) ≤
      h.val.1 * (a * x.1 + b * y.1) + h.val.2 * (a * x.2 + b * y.2)
    nlinarith
  have hFstrict : StrictConcaveOn ℝ (quadrantInclusion '' closedUnitDirections)
      (supportObjective g h) := by
    unfold supportObjective
    exact hstrict.add_concaveOn hlinear
  have hξmem : quadrantInclusion ξ.val ∈ quadrantInclusion '' closedUnitDirections := by
    exact ⟨ξ.val, ξ.property.2.2, rfl⟩
  -- Two contact directions would be two maxima of a strictly concave function.
  apply Set.ext
  intro η
  constructor
  · intro hη
    have hηsupport : SupportsAt g η h.val := hη
    have hηmem : quadrantInclusion η.val ∈ quadrantInclusion '' closedUnitDirections := by
      exact ⟨η.val, η.property.2.2, rfl⟩
    have hηmax := supportObjective_isMaxOn g η h hηsupport
    have hξmax := supportObjective_isMaxOn g ξ h hξ
    have hpoints := hFstrict.eq_of_isMaxOn hηmax hξmax hηmem hξmem
    have hcoords : η.val = ξ.val := by
      have hcoords := congrArg toQuadrant hpoints
      simpa only [toQuadrant_quadrantInclusion] using hcoords
    apply Subtype.ext
    exact hcoords
  · intro hη
    have hηeq : η = ξ := Set.mem_singleton_iff.mp hη
    subst η
    exact hξ

/-- Under the strict concavity assumption of Theorem A.4(d), the union of the
two one-sided support faces at any closed-unit direction is that direction
alone. The support-set criterion is in Section 2.1 of arXiv:1908.09040v3. -/
theorem directionSupportFaces_eq_singleton_of_strictConcavity
    (μ : MeasureTheory.Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (hstrict : StrictConcaveOn ℝ (quadrantInclusion '' closedUnitDirections)
      (quadrantExtension g))
    (ζ : {q : Quadrant // q ∈ closedUnitDirections}) :
    directionSupportFaces μ g hShape ζ = {ζ.val} := by
  by_cases hInterior : 0 < ζ.val.1 ∧ 0 < ζ.val.2
  · let ξ : InteriorDirection := ⟨ζ.val, ⟨hInterior.1, hInterior.2, by
      exact ζ.property⟩⟩
    -- Strict concavity pins each one-sided support face to the contact direction.
    have htilts := oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
    have hfalse : supportFace g (oneSidedSupportTilt μ g hShape ξ false) = {ξ} := by
      apply supportFace_eq_singleton_of_strictConcavity g hstrict ξ _
      simpa only [oneSidedSupportTilt] using htilts.1
    have htrue : supportFace g (oneSidedSupportTilt μ g hShape ξ true) = {ξ} := by
      apply supportFace_eq_singleton_of_strictConcavity g hstrict ξ _
      simpa only [oneSidedSupportTilt] using htilts.2.1
    simp only [directionSupportFaces, dite_eq_left hInterior]
    rw [supportFacesUnion, hfalse, htrue]
    simp only [Set.union_self, Set.image_singleton]
    rfl
  -- A closed-unit direction outside the interior is an axis singleton by definition.
  · simp only [directionSupportFaces, dite_eq_right hInterior]

/-- Strict concavity makes the direction-support set a singleton, so directedness
into it gives normalized convergence. This is the deterministic implication behind
Theorem A.4(d) of arXiv:1908.09040v3 and Theorem 2.1(ii) of arXiv:1510.00860v1. -/
theorem normalizedRay_tendsto_of_strictConcavity_and_directedInto
    (μ : MeasureTheory.Measure ℝ)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (hstrict : StrictConcaveOn ℝ (quadrantInclusion '' closedUnitDirections)
      (quadrantExtension g))
    (ζ : {q : Quadrant // q ∈ closedUnitDirections})
    (x : Lattice) (π : ℕ → Lattice) (hstart : π 0 = x)
    (hsteps : IsUpRightRay π)
    (hdirected : IsDirectedInto π (directionSupportFaces μ g hShape ζ)) :
    Tendsto (fun n : ℕ => (((π n).1 : ℝ) / (n : ℝ), ((π n).2 : ℝ) / (n : ℝ)))
      atTop (𝓝 (quadrantInclusion ζ.val)) := by
  have hfaces := directionSupportFaces_eq_singleton_of_strictConcavity
    μ g hShape hstrict ζ
  have hsum : (ζ.val.1 : ℝ) + (ζ.val.2 : ℝ) = 1 := by
    exact ζ.property
  -- Directedness and the singleton support set identify every normalized cluster point.
  have hcluster : ∀ η : ℝ × ℝ,
      MapClusterPt η atTop
        (fun n : ℕ => (((π n).1 : ℝ) / (n : ℝ), ((π n).2 : ℝ) / (n : ℝ))) →
      η = ((ζ.val.1 : ℝ), 1 - (ζ.val.1 : ℝ)) := by
    intro η hη
    have himage : η ∈ quadrantInclusion '' ({ζ.val} : Set Quadrant) := by
      simpa only [hfaces] using hdirected η hη
    rcases himage with ⟨q, hq, hcoords⟩
    have hqeq : q = ζ.val := Set.mem_singleton_iff.mp hq
    subst q
    have hfirst : η.1 = (ζ.val.1 : ℝ) := (congrArg Prod.fst hcoords).symm
    have hsecond : η.2 = (ζ.val.2 : ℝ) := (congrArg Prod.snd hcoords).symm
    apply Prod.ext
    · exact hfirst
    · rw [hsecond]
      linarith
  -- Boundedness and a unique cluster point give convergence of the rooted up-right ray.
  have hlimit := ordinary_ray_normalized_tendsto_of_unique_cluster
    x π hstart hsteps (ζ.val.1 : ℝ) hcluster
  have htarget : quadrantInclusion ζ.val =
      ((ζ.val.1 : ℝ), 1 - (ζ.val.1 : ℝ)) := by
    apply Prod.ext
    · rfl
    · change (ζ.val.2 : ℝ) = 1 - (ζ.val.1 : ℝ)
      linarith
  rw [htarget]
  exact hlimit

end LPP.GeodesicGeometry
