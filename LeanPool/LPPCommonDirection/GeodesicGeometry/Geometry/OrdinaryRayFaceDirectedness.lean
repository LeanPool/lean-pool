/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ApproachesFaceInterval
public import LeanPool.LPPCommonDirection.Busemann.Geometry.OrdinaryGeodesicClusterBounds
public import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportFaceIntervals
import Mathlib.Tactic

/-!
# Directedness from support-face confinement

Endpoint ratios confined to a support-face interval put all normalized cluster points in that
face. This converts calibrated endpoint confinement into the directedness conclusion of Theorem
A.4(a) of arXiv:1908.09040v3.
-/

@[expose] public section

open Filter LPPDifferentiability LPP.Busemann
open scoped NNReal Topology

namespace LPP.GeodesicGeometry

/-- An ordinary up-right ray whose endpoint directions approach an interval
inside one support face is directed into that face. This deterministic cluster-point
argument supports Theorem A.4(a) of arXiv:1908.09040v3. Concavity and the
support-face definition (2.6) of arXiv:1510.00860v2 give the face inclusion. -/
theorem isDirectedInto_supportFace_of_approachesFaceInterval
    (g : Quadrant → ℝ)
    (hconc : ∀ (u v : Quadrant) (a b : ℝ≥0), a + b = 1 →
      (a : ℝ) * g u + (b : ℝ) * g v ≤ g (a • u + b • v))
    (hhom : ∀ (c : ℝ≥0) (z : Quadrant), g (c • z) = (c : ℝ) * g z)
    (h : SupportTilt g)
    (left right : InteriorDirection)
    (hleft : left ∈ supportFace g h)
    (hright : right ∈ supportFace g h)
    (γ : ℕ → Lattice) (xroot : Lattice)
    (hray : IsUpRightRay γ)
    (d : ℕ → ℕ × ℕ)
    (hLen : ∀ n, (d n).1 + (d n).2 = n)
    (hTerminal : ∀ n,
      γ n = xroot + (((d n).1 : ℤ), ((d n).2 : ℤ)))
    (hApproaches : approachesFaceInterval d left right) :
    IsDirectedInto γ (Subtype.val '' supportFace g h) := by
  intro η hCluster
  -- The length identity at zero identifies the ray's starting point.
  have hd0 : d 0 = (0, 0) := by
    have hLengthZero := hLen 0
    apply Prod.ext <;> omega
  have hstart : γ 0 = xroot := by
    calc
      γ 0 = xroot + (((d 0).1 : ℤ), ((d 0).2 : ℤ)) := hTerminal 0
      _ = xroot := by rw [hd0]; simp
  let a : ℕ → ℝ := fun n =>
    (((γ n).1 - xroot.1 : ℤ) : ℝ) / (n : ℝ)
  -- The up-right normalization bounds cluster directions by the horizontal liminf and limsup.
  have hOrd := ordinary_ray_normalized_cluster_bounds xroot γ hstart hray
  have hClusterBounds :
      liminf a atTop ≤ η.1 ∧ η.1 ≤ limsup a atTop ∧ η.1 + η.2 = 1 := by
    simpa only [a] using (hOrd.2.2.2 η hCluster)
  -- The terminal identity and length identity identify the endpoint ratios
  -- with the horizontal coordinate ratio used by the cluster bound.
  have hEndpointCoordinate (n : ℕ) :
      (γ n).1 - xroot.1 = ((d n).1 : ℤ) := by
    have h := congrArg Prod.fst (hTerminal n)
    simp only [Prod.fst_add] at h
    omega
  have hA (n : ℕ) : a n = ((d n).1 : ℝ) / (n : ℝ) := by
    dsimp only [a]
    have hcoordinateReal :
        ((γ n).1 : ℝ) - (xroot.1 : ℝ) = ((d n).1 : ℝ) := by
      exact_mod_cast hEndpointCoordinate n
    rw [Int.cast_sub, hcoordinateReal]
  have hRatioIdent :
      (fun n : ℕ =>
        ((d n).1 : ℝ) / (((d n).1 + (d n).2 : ℕ) : ℝ)) = a := by
    funext n
    rw [hLen n]
    exact (hA n).symm
  have hLeftRatio : (left.val.1 : ℝ) ≤ liminf a atTop := by
    simpa only [hRatioIdent] using hApproaches.2.1
  have hRightRatio : limsup a atTop ≤ (right.val.1 : ℝ) := by
    simpa only [hRatioIdent] using hApproaches.2.2
  -- The interval limits place each cluster direction between the endpoints.
  have hBetween :
      (left.val.1 : ℝ) ≤ η.1 ∧ η.1 ≤ (right.val.1 : ℝ) :=
    ⟨hLeftRatio.trans hClusterBounds.1,
      hClusterBounds.2.1.trans hRightRatio⟩
  -- Positive endpoint coordinates make the cluster point an interior direction.
  have hleftPosReal : 0 < (left.val.1 : ℝ) := by
    exact_mod_cast left.property.1
  have hη₁Pos : 0 < η.1 := hleftPosReal.trans_le hBetween.1
  have hright₂Pos : 0 < (right.val.2 : ℝ) := by
    exact_mod_cast right.property.2.1
  have hrightSum : (right.val.1 : ℝ) + (right.val.2 : ℝ) = 1 := by
    exact_mod_cast right.property.2.2
  have hη₂Pos : 0 < η.2 := by
    linarith only [hBetween.2, hright₂Pos, hrightSum, hClusterBounds.2.2]
  let ξ : InteriorDirection :=
    ⟨(Real.toNNReal η.1, Real.toNNReal η.2),
      ⟨Real.toNNReal_pos.mpr hη₁Pos,
        Real.toNNReal_pos.mpr hη₂Pos, by
          rw [Real.coe_toNNReal η.1 hη₁Pos.le,
            Real.coe_toNNReal η.2 hη₂Pos.le]
          exact hClusterBounds.2.2⟩⟩
  have hleftξ : left.val.1 ≤ ξ.val.1 := by
    apply NNReal.coe_le_coe.1
    change (left.val.1 : ℝ) ≤ (Real.toNNReal η.1 : ℝ)
    rw [Real.coe_toNNReal η.1 hη₁Pos.le]
    exact hBetween.1
  have hξright : ξ.val.1 ≤ right.val.1 := by
    apply NNReal.coe_le_coe.1
    change (Real.toNNReal η.1 : ℝ) ≤ (right.val.1 : ℝ)
    rw [Real.coe_toNNReal η.1 hη₁Pos.le]
    exact hBetween.2
  -- Concavity and (2.6) of arXiv:1510.00860v2 keep the interpolated point in this face.
  have hξFace : ξ ∈ supportFace g h :=
    supportFace_mem_of_between g hconc hhom h left right ξ
      hleft hright hleftξ hξright
  -- The constructed direction has the same coordinates as the cluster point.
  have hCoordinates : quadrantInclusion ξ.val = η := by
    apply Prod.ext
    · change (Real.toNNReal η.1 : ℝ) = η.1
      exact Real.coe_toNNReal η.1 hη₁Pos.le
    · change (Real.toNNReal η.2 : ℝ) = η.2
      exact Real.coe_toNNReal η.2 hη₂Pos.le
  refine ⟨ξ.val, ?_, hCoordinates⟩
  exact ⟨ξ, hξFace, rfl⟩

end LPP.GeodesicGeometry
