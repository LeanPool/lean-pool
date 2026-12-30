/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicCocycleConfinement
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay

/-!
# Horizontal ratios and direction intervals

Horizontal order of rays orders their lower and upper displacement ratios. Bounds on these
ratios are equivalent to directedness into the corresponding interior interval, as used in
Theorem A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter LPPDifferentiability LPP.Busemann
open scoped Topology

namespace LPP.GeodesicGeometry

/-- For two up-right rays from the same root, pointwise horizontal order puts
their root-based horizontal liminf and limsup in the same order. This comparison
supports `bus:geo` in Geodesics with a common direction. -/
theorem horizontal_ratio_limits_mono
    (x : Lattice) (π γ : ℕ → Lattice)
    (hπStart : π 0 = x) (hπRay : IsUpRightRay π)
    (hγStart : γ 0 = x) (hγRay : IsUpRightRay γ)
    (hOrder : ∀ n, (π n).1 ≤ (γ n).1) :
    liminf (fun n : ℕ => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)) atTop ≤
        liminf (fun n : ℕ => (((γ n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)) atTop ∧
      limsup (fun n : ℕ => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)) atTop ≤
        limsup (fun n : ℕ => (((γ n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)) atTop := by
  let a : ℕ → ℝ := fun n => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)
  let b : ℕ → ℝ := fun n => (((γ n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)
  -- The ordinary-ray normalization bounds each root-based ratio sequence.
  have hπ := ordinary_ray_normalized_cluster_bounds x π hπStart hπRay
  have hγ := ordinary_ray_normalized_cluster_bounds x γ hγStart hγRay
  have haBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) a :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n => (hπ.1 n).1)
  have hbAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) b :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => (hγ.1 n).2)
  -- Pointwise horizontal order gives pointwise order of the normalized ratios.
  have hab : ∀ᶠ n in atTop, a n ≤ b n := Eventually.of_forall fun n => by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast sub_le_sub_right (hOrder n) x.1
  -- The bounded liminf and limsup comparison lemmas give both conclusions.
  exact ⟨liminf_le_liminf hab haBelow hbAbove.isCoboundedUnder_ge,
    limsup_le_limsup hab haBelow.isCoboundedUnder_le hbAbove⟩

/-- Directedness into an interval bounds the lower and upper horizontal
displacement ratios. This deterministic normalization step supports
Theorem A.4(a) of arXiv:1908.09040v3. -/
theorem horizontal_ratio_bounds_of_isDirectedInto
    (x : Lattice) (π : ℕ → Lattice)
    (hStart : π 0 = x) (hRay : IsUpRightRay π)
    (A : Set InteriorDirection)
    (left right : InteriorDirection)
    (hBounds : ∀ η ∈ A,
      (left.val.1 : ℝ) ≤ (η.val.1 : ℝ) ∧
        (η.val.1 : ℝ) ≤ (right.val.1 : ℝ))
    (hDirected : IsDirectedInto π (Subtype.val '' A)) :
    let a : ℕ → ℝ :=
      fun n => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)
    (left.val.1 : ℝ) ≤ liminf a atTop ∧
      limsup a atTop ≤ (right.val.1 : ℝ) := by
  let a : ℕ → ℝ := fun n => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)
  have hData := ordinary_ray_normalized_cluster_bounds x π hStart hRay
  have hBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) a :=
    isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun n => (hData.1 n).1)
  have hAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) a :=
    isBoundedUnder_of_eventually_le
      (Filter.Eventually.of_forall fun n => (hData.1 n).2)
  -- Directedness places every normalized cluster point in the interval.
  have hClusterBounds (η : ℝ × ℝ)
      (hη : MapClusterPt η atTop
        (fun n : ℕ => (((π n).1 : ℝ) / (n : ℝ),
          ((π n).2 : ℝ) / (n : ℝ)))) :
      (left.val.1 : ℝ) ≤ η.1 ∧ η.1 ≤ (right.val.1 : ℝ) := by
    obtain ⟨q, hq, hqEq⟩ := hDirected η hη
    obtain ⟨ζ, hζ, hζEq⟩ := hq
    have hqCoord : (q.1 : ℝ) = η.1 := by
      have h := congrArg Prod.fst hqEq
      change (q.1 : ℝ) = η.1 at h
      exact h
    have hζCoord : (ζ.val.1 : ℝ) = (q.1 : ℝ) :=
      congrArg (fun v : Quadrant => (v.1 : ℝ)) hζEq
    have hCoord : (ζ.val.1 : ℝ) = η.1 := hζCoord.trans hqCoord
    have hζBounds := hBounds ζ hζ
    exact ⟨hζBounds.1.trans_eq hCoord, hCoord.symm.trans_le hζBounds.2⟩
  -- Attained liminf and limsup cluster values transfer the endpoint bounds.
  have hInfCluster : MapClusterPt (liminf a atTop) atTop a :=
    MapClusterPt.liminf hAbove.isCoboundedUnder_ge hBelow
  have hSupCluster : MapClusterPt (limsup a atTop) atTop a :=
    MapClusterPt.limsup hBelow.isCoboundedUnder_le hAbove
  have hInfNorm := normalized_ray_cluster_of_horizontal_ratio_cluster
    x π hStart hRay (liminf a atTop) hInfCluster
  have hSupNorm := normalized_ray_cluster_of_horizontal_ratio_cluster
    x π hStart hRay (limsup a atTop) hSupCluster
  refine ⟨?_, ?_⟩
  · simpa only [Prod.fst] using
      (hClusterBounds (liminf a atTop, 1 - liminf a atTop) hInfNorm).1
  · simpa only [Prod.fst] using
      (hClusterBounds (limsup a atTop, 1 - limsup a atTop) hSupNorm).2

/-- Scalar ratio bounds put every normalized cluster point in the interval of
interior directions. The unit coordinate sum is retained when the point is
identified with an InteriorDirection, as in Theorem A.4(a). -/
theorem isDirectedInto_of_horizontal_ratio_bounds
    (x : Lattice) (π : ℕ → Lattice)
    (hStart : π 0 = x) (hRay : IsUpRightRay π)
    (A : Set InteriorDirection)
    (left right : InteriorDirection)
    (hInterval : ∀ η : InteriorDirection,
      η ∈ A ↔ left.val.1 ≤ η.val.1 ∧ η.val.1 ≤ right.val.1)
    (hBounds :
      (left.val.1 : ℝ) ≤
        liminf
          (fun n : ℕ => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ))
          atTop ∧
      limsup
          (fun n : ℕ => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ))
          atTop ≤
        (right.val.1 : ℝ)) :
    IsDirectedInto π (Subtype.val '' A) := by
  let a : ℕ → ℝ := fun n => (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)
  have hData := ordinary_ray_normalized_cluster_bounds x π hStart hRay
  -- Every normalized cluster point has unit sum and lies between the strict
  -- interior endpoints, so it represents a genuine InteriorDirection.
  intro η hη
  have hηData := hData.2.2.2 η hη
  have hηHorizontal :
      (left.val.1 : ℝ) ≤ η.1 ∧ η.1 ≤ (right.val.1 : ℝ) := by
    have hηLower : liminf a atTop ≤ η.1 := by
      simpa only [Prod.fst] using hηData.1
    have hηUpper : η.1 ≤ limsup a atTop := by
      simpa only [Prod.fst] using hηData.2.1
    constructor
    · exact hBounds.1.trans hηLower
    · exact hηUpper.trans hBounds.2
  have hLeftFirstPos : (0 : ℝ) < (left.val.1 : ℝ) := by
    exact_mod_cast left.property.1
  have hηFirstPos : 0 < η.1 := by
    exact hLeftFirstPos.trans_le hηHorizontal.1
  have hRightSecondPos : 0 < (right.val.2 : ℝ) := by
    exact_mod_cast right.property.2.1
  have hRightUnit : (right.val.1 : ℝ) + (right.val.2 : ℝ) = 1 := by
    exact_mod_cast right.property.2.2
  have hRightFirstLtOne : (right.val.1 : ℝ) < 1 := by
    linarith
  have hηSecondPos : 0 < η.2 := by
    linarith [hηData.2.2, hηHorizontal.2, hRightFirstLtOne]
  have hCoordinates :
      quadrantInclusion (toQuadrant η) = η :=
    quadrantInclusion_toQuadrant η hηFirstPos.le hηSecondPos.le
  let ζ : InteriorDirection :=
    ⟨toQuadrant η,
      ⟨Real.toNNReal_pos.mpr hηFirstPos,
        Real.toNNReal_pos.mpr hηSecondPos, by
          change (quadrantInclusion (toQuadrant η)).1 +
            (quadrantInclusion (toQuadrant η)).2 = 1
          rw [hCoordinates]
          exact hηData.2.2⟩⟩
  have hζCoordinates : quadrantInclusion ζ.val = η := hCoordinates
  have hζFirst : (ζ.val.1 : ℝ) = η.1 := by
    have h := congrArg Prod.fst hζCoordinates
    exact h
  have hζBounds : left.val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ right.val.1 := by
    constructor
    · apply NNReal.coe_le_coe.mp
      rw [hζFirst]
      exact hηHorizontal.1
    · apply NNReal.coe_le_coe.mp
      rw [hζFirst]
      exact hηHorizontal.2
  have hζA : ζ ∈ A := (hInterval ζ).2 hζBounds
  -- Map the constructed interior direction back into the directed set.
  change η ∈ quadrantInclusion '' (Subtype.val '' A)
  exact ⟨ζ.val, ⟨ζ, hζA, rfl⟩, hζCoordinates⟩

end LPP.GeodesicGeometry
