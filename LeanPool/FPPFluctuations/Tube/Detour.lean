/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Tube.Cover
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Path

/-! # The rectangle connections at the extended endpoints -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open FPPFluctuations.Strip FPPFluctuations.Cells

namespace FPPFluctuations.Tube

theorem tube_singleton_isRectBox (p : Pt 1) : IsRectBox {p} p := by
  have h := tube_rect_isRectBox (AffineIsometryEquiv.refl ℝ (Pt 1)) (Pt.lon p) (trv p)
      (a := 0) (b := 0) le_rfl le_rfl
  simpa [tube_rect_zero, tube_pt_eta] using h

theorem tube_vseg_isRectBox (p : Pt 1) {W : ℝ} (hW : 0 ≤ W) :
    IsRectBox (vseg (Pt.lon p) (trv p) W) p := by
  have h := tube_rect_isRectBox (AffineIsometryEquiv.refl ℝ (Pt 1)) (Pt.lon p) (trv p)
    (a := 0) (b := W / 2) le_rfl (by positivity)
  simpa [tube_vseg_eq_rect, tube_pt_eta] using h

theorem tube_vseg_diameter {x y W : ℝ} {v w : Pt 1}
    (hv : v ∈ vseg x y W) (hw : w ∈ vseg x y W) : dist v w ≤ W := by
  have h := dist_triangle v (pt x y) w
  rw [dist_comm (pt x y)] at h
  linarith only [h, tube_cell_center_dist hv, tube_cell_center_dist hw]

theorem tube_infDist_center_le {a p z : Pt 1} :
    infDist z (line[ℝ, a, p] : Set (Pt 1)) ≤ dist z p :=
  infDist_le_dist_of_mem (right_mem_affineSpan_pair ℝ a p)

theorem tube_infDist_first_le {a p z : Pt 1} :
    infDist z (line[ℝ, a, p] : Set (Pt 1)) ≤ dist z a :=
  infDist_le_dist_of_mem (left_mem_affineSpan_pair ℝ a p)

theorem tube_row_connector (g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1) {s W R r a : ℝ} {i j : ℤ}
    (hs : 0 < s) (hW : 0 ≤ W) (hWs : W ≤ s / 4096) (hR : 2 ≤ R)
    (hrs : s ≤ r) (hr : r ≤ 2 * s)
    (ha : a = -(2 * R * s) ∨ a = r + 2 * R * s)
    (hx : |(i : ℝ) * tubeMesh s j| ≤ (R + 1) * s)
    (hy : |(j : ℝ) * W| ≤ (R + 1) * s) :
    let x := (i : ℝ) * tubeMesh s j
    let y := (j : ℝ) * W
    let p := g (pt a 0)
    let q := g (pt x y)
    let J := g '' tubeRect x y (tubeMesh s j / 2) (W / 2)
    s ≤ dist p q ∧ dist p q ≤ (8 * R + 8) * s ∧ IsRectBox J q ∧
      (∀ z ∈ J, ∀ z' ∈ J, dist z z' ≤ dist p q / 128) ∧
      (∀ z ∈ J, infDist z (line[ℝ, p, q] : Set (Pt 1)) ≤ W) ∧
      (∀ z ∈ J, dist p z ≤ (8 * R + 8) * s) := by
  dsimp only
  set x := (i : ℝ) * tubeMesh s j
  set y := (j : ℝ) * W
  set J := g '' tubeRect x y (tubeMesh s j / 2) (W / 2)
  have hRs := mul_le_mul_of_nonneg_right hR hs.le
  have hxa : s ≤ |x - a| := by
    obtain h | h := ha
    · exact (show s ≤ x - a by linarith only [(abs_le.mp hx).1, h, hRs, hs]).trans
        (le_abs_self _)
    · exact (show s ≤ -(x - a) by linarith only [(abs_le.mp hx).2, h, hRs, hrs, hs]).trans
        (neg_le_abs _)
  have hab : |a| ≤ (2 * R + 2) * s := by
    have hpos : 0 ≤ 2 * R * s := by positivity
    obtain h | h := ha
    · rw [h, abs_neg, abs_of_nonneg hpos]
      linarith only [hs]
    · rw [h, abs_of_nonneg (by linarith only [hrs, hs, hpos])]
      linarith only [hr]
  have hax : |a - x| ≤ (3 * R + 3) * s :=
    (abs_sub _ _).trans (by linarith only [hab, hx])
  have hd : s ≤ dist (g (pt a 0)) (g (pt x y)) := by
    rw [g.dist_map]
    have h := (tube_dist_bounds (pt a 0) (pt x y)).1
    rw [tube_lon_pt, tube_lon_pt, abs_sub_comm a x] at h
    exact hxa.trans h
  have hd' : dist (g (pt a 0)) (g (pt x y)) ≤ (4 * R + 4) * s := by
    rw [g.dist_map]
    have h := (tube_dist_bounds (pt a 0) (pt x y)).2.2
    simp only [tube_lon_pt, tube_trv_pt, zero_sub, abs_neg] at h
    exact h.trans (by linarith only [hax, hy])
  have hj : g (pt x y) ∈ J := by
    refine ⟨pt x y, ?_, rfl⟩
    simp only [tubeRect, mem_ofPred_eq, tube_lon_pt, tube_trv_pt, sub_self, abs_zero]
    exact ⟨div_nonneg (tube_mesh_pos hs j).le (by norm_num), div_nonneg hW (by norm_num)⟩
  have hdiam (z : Pt 1) (hz : z ∈ J) (z' : Pt 1) (hz' : z' ∈ J) :
      dist z z' ≤ s / 128 := by
    have h := tube_rect_dist_le g hz hz'
    linarith only [h, tube_mesh_le hs.le j, hWs, hs]
  refine ⟨hd, hd'.trans (by linarith only [hRs, hs]),
    tube_rect_isRectBox g x y (div_nonneg (tube_mesh_pos hs j).le (by norm_num)) (div_nonneg hW (by
      norm_num)),
    fun z hz z' hz' => (hdiam z hz z' hz').trans (by linarith only [hd]), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact tube_infDist_row_le g hs hW hxa hz
  · intro z hz
    have h := dist_triangle (g (pt a 0)) (g (pt x y)) z
    exact h.trans (by linarith only [hd', hdiam _ hj _ hz, hRs, hs])

theorem tube_grid_index_bound {s R : ℝ} (hs : 0 < s) {i j : ℤ}
    (hi : |(i : ℝ) * tubeMesh s j| ≤ (R + 1) * s) :
    |(i : ℝ)| ≤ (1024 * (R + 1)) * (|(j : ℝ)| + 1) := by
  rw [abs_mul, abs_of_pos (tube_mesh_pos hs j), tubeMesh, ← mul_div_assoc,
    div_le_iff₀ (by positivity)] at hi
  rw [Nat.cast_natAbs, Int.cast_abs] at hi
  apply le_of_mul_le_mul_right _ hs
  linarith only [hi, show (R + 1) * s * (1024 * (|(j : ℝ)| + 1)) =
    (1024 * (R + 1) * (|(j : ℝ)| + 1)) * s by ring]

end FPPFluctuations.Tube
