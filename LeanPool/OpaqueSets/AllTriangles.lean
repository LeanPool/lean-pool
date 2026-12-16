/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.AffineTriangles
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Coordinates for every planar triangle with interior. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory PlanarOpaqueSets
open scoped InnerProductSpace

theorem equilateral_inner_disk :
    closedBall (mkE2 (1 / 2) (1 / 4)) (1 / 10) ⊆ unitEquilateralTriangle := by
  intro x hx
  let c := mkE2 (1 / 2) (1 / 4)
  have hnorm : ‖x - c‖ ≤ 1 / 10 := by simpa only [mem_closedBall, dist_eq_norm] using hx
  have hcoord (i : Fin 2) : |x i - c i| ≤ 1 / 10 := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (x - c) i).trans hnorm
  have h0 := abs_le.mp (hcoord 0)
  have h1 := abs_le.mp (hcoord 1)
  simp only [c, mkE2_zero, mkE2_one] at h0 h1
  have hk : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hL := mul_le_mul_of_nonneg_left h0.1 (Real.sqrt_nonneg 3)
  have hR := mul_le_mul_of_nonneg_left h0.2 (Real.sqrt_nonneg 3)
  apply (mem_unitEquilateralTriangle_iff x).mpr
  exact ⟨by linarith, by nlinarith only [hR, h1.2, hk], by nlinarith only [hL, h1.2, hk]⟩

private theorem triple_range (a b c : Space 2) :
    range (![a, b, c] : Fin 3 → Space 2) = ({a, b, c} : Set _) := by
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]

private theorem triple_basis {a b c : Space 2} (h : (interior (convexHull ℝ
  ({a, b, c} : Set _))).Nonempty) :
    ∃ B : AffineBasis (Fin 3) ℝ (Space 2), range B = ({a, b, c} : Set _) := by
  let v : Fin 3 → Space 2 := ![a, b, c]
  have htop : affineSpan ℝ (range v)=⊤ := by
    rw [show range v = ({a, b, c} : Set _) from triple_range ..]
    exact affineSpan_eq_top_of_nonempty_interior h
  have hd : vectorSpan ℝ (range v)=⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  have hi := (affineIndependent_iff_finrank_vectorSpan_eq ℝ v
    (show Fintype.card (Fin 3) = 2 + 1 by simp)).mpr
    (by rw [hd, finrank_top, finrank_euclideanSpace_fin])
  exact ⟨⟨v, hi, htop⟩, triple_range ..⟩

theorem exists_affine_equilateral_of_triangle {a b c : Space 2}
    (h : (interior (convexHull ℝ ({a, b, c} : Set _))).Nonempty) :
    ∃ e : Space 2 ≃ᵃ[ℝ] Space 2,
      e '' unitEquilateralTriangle = convexHull ℝ ({a, b, c} : Set _) := by
  have hin : (interior unitEquilateralTriangle).Nonempty := by
    have hs := interior_mono equilateral_inner_disk
    exact ⟨_, hs (mem_interior_iff_mem_nhds.mpr
      (closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 10)))⟩
  obtain ⟨A, hA⟩ := triple_basis (a := mkE2 0 0) (b := mkE2 1 0)
    (c := mkE2 (1 / 2) (Real.sqrt 3 / 2)) hin
  obtain ⟨B, hB⟩ := triple_basis h
  obtain ⟨e, _, he⟩ := affineBasis_hull_transport A B (0 : Fin 3)
  simp only [hA, hB] at he
  exact ⟨e, he⟩

theorem triangle_planarJonesGap_pos {K : Set (Space 2)} (hK : FullBody K) (a b c : Space 2)
    (he : K = convexHull ℝ ({a, b, c} : Set _)) : 0 < planarJonesGap K := by
  obtain ⟨e, hh⟩ := exists_affine_equilateral_of_triangle (a := a) (b := b) (c := c) (he ▸ hK.2.2)
  rw [he, ← hh]
  exact affine_equilateral_gap_pos e

end OpaqueSets
