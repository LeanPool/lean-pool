/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
import LeanPool.FPPFluctuations.Tube.Geometry

/-! # Rectangles covering an ellipticity ball in the chord coordinates -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open FPPFluctuations.Strip FPPFluctuations.Cells

namespace FPPFluctuations.Tube

/-- Axis-aligned centered rectangle with longitudinal and transverse half-widths `a` and `b`. -/
def tubeRect (x y a b : ℝ) : Set (Pt 1) :=
  {z | |Pt.lon z - x| ≤ a ∧ |trv z - y| ≤ b}

theorem tube_rect_isRectBox (g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1) (x y : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsRectBox (g '' tubeRect x y a b) (g (pt x y)) := by
  refine ⟨(AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt x y)).trans g, a, fun _ => b,
    ha, fun _ => hb, by simp, ?_⟩
  have he : tubeRect x y a b = (AffineIsometryEquiv.constVAdd ℝ (Pt 1) (pt x y)) ''
      {z | |Pt.lon z| ≤ a ∧ ∀ k, |Pt.tr z k| ≤ b} := by
    ext z
    constructor
    · rintro ⟨hz₁, hz₂⟩
      refine ⟨z - pt x y, ⟨?_, ?_⟩, ?_⟩
      · simpa only [Pt.lon_sub, tube_lon_pt] using hz₁
      · intro k
        fin_cases k
        change |trv (z - pt x y)| ≤ b
        simpa only [tube_trv_sub, tube_trv_pt] using hz₂
      · change pt x y + (z - pt x y) = z
        abel
    · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      change |Pt.lon (pt x y + z) - x| ≤ a ∧ |trv (pt x y + z) - y| ≤ b
      have ht : trv (pt x y + z) = y + trv z := by
        calc
          trv (pt x y + z) = trv (pt x y) + trv z := by simp [trv, Pt.tr_add]
          _ = _ := by rw [tube_trv_pt]
      rw [Pt.lon_add, tube_lon_pt, ht, add_sub_cancel_left, add_sub_cancel_left]
      exact ⟨hz₁, hz₂ 0⟩
  rw [he, image_image]
  rfl

theorem tube_vseg_eq_rect (x y W : ℝ) : vseg x y W = tubeRect x y 0 (W / 2) := by
  ext z
  simp [vseg, tubeRect, sub_eq_zero]

theorem tube_rect_zero (x y : ℝ) : tubeRect x y 0 0 = {pt x y} := by
  ext z
  simp only [tubeRect, mem_ofPred_eq, abs_nonpos_iff, sub_eq_zero, mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [← h₁, ← h₂, tube_pt_eta]
  · rintro rfl
    simp

theorem tube_rect_dist_le (g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1) {x y a b : ℝ} {p q : Pt 1}
    (hp : p ∈ g '' tubeRect x y a b) (hq : q ∈ g '' tubeRect x y a b) :
    dist p q ≤ 2 * a + 2 * b := by
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  rw [g.dist_map]
  have h₁ := abs_sub_le (Pt.lon p) x (Pt.lon q)
  have h₂ := abs_sub_le (trv p) y (trv q)
  rw [abs_sub_comm x (Pt.lon q)] at h₁
  rw [abs_sub_comm y (trv q)] at h₂
  exact (tube_dist_bounds p q).2.2.trans (by linarith only [h₁, h₂, hp.1, hp.2, hq.1, hq.2])

/-- The box height is `W`. Its longitudinal width decreases with its row index. -/
def tubeMesh (s : ℝ) (j : ℤ) : ℝ := s / (1024 * ((j.natAbs : ℝ) + 1))

theorem tube_mesh_pos {s : ℝ} (hs : 0 < s) (j : ℤ) : 0 < tubeMesh s j := by
  unfold tubeMesh
  positivity

theorem tube_mesh_le {s : ℝ} (hs : 0 ≤ s) (j : ℤ) : tubeMesh s j ≤ s / 1024 := by
  unfold tubeMesh
  exact div_le_div_of_nonneg_left hs (by norm_num) (by
    nlinarith [Nat.cast_nonneg (α := ℝ) j.natAbs])

theorem tube_floor_cell (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ i : ℤ, |x - i * d| ≤ d / 2 := by
  set i := ⌊x / d + 1 / 2⌋
  have h₁ := Int.floor_le (x / d + 1 / 2)
  have h₂ := Int.lt_floor_add_one (x / d + 1 / 2)
  refine ⟨i, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := (le_div_iff₀ hd).mp (show (i : ℝ) - 1 / 2 ≤ x / d by linarith only [h₁])
    linarith
  · have := (div_le_iff₀ hd).mp (show x / d ≤ (i : ℝ) + 1 / 2 by linarith only [h₂])
    linarith

theorem tube_cover {s W R : ℝ} (hs : 0 < s) (hW : 0 < W) (hWs : W ≤ s)
    {z : Pt 1} (hx : |Pt.lon z| ≤ R * s) (hy : |trv z| ≤ R * s) :
    ∃ i j : ℤ,
      z ∈ tubeRect (i * tubeMesh s j) (j * W) (tubeMesh s j / 2) (W / 2) ∧
      |(i : ℝ) * tubeMesh s j| ≤ (R + 1) * s ∧ |(j : ℝ) * W| ≤ (R + 1) * s := by
  obtain ⟨j, hj⟩ := tube_floor_cell (trv z) hW
  obtain ⟨i, hi⟩ := tube_floor_cell (Pt.lon z) (tube_mesh_pos hs j)
  refine ⟨i, j, ⟨hi, hj⟩, ?_, ?_⟩
  · have h := abs_sub_le ((i : ℝ) * tubeMesh s j) (Pt.lon z) 0
    rw [sub_zero, sub_zero, abs_sub_comm ((i : ℝ) * tubeMesh s j) (Pt.lon z)] at h
    linarith only [h, hx, hi, tube_mesh_le hs.le j, hs]
  · have h := abs_sub_le ((j : ℝ) * W) (trv z) 0
    rw [sub_zero, sub_zero, abs_sub_comm ((j : ℝ) * W) (trv z)] at h
    linarith only [h, hy, hj, hWs, hs]

/-- In a row box, the chord to either extended endpoint stays within `W` of the box. -/
theorem tube_infDist_row_le (g : Pt 1 ≃ᵃⁱ[ℝ] Pt 1) {s W a : ℝ} {i j : ℤ}
    (hs : 0 < s) (hW : 0 ≤ W) (ha : s ≤ |(i : ℝ) * tubeMesh s j - a|)
    {z : Pt 1} (hz : z ∈ tubeRect (i * tubeMesh s j) (j * W) (tubeMesh s j / 2) (W / 2)) :
    infDist (g z) (line[ℝ, g (pt a 0), g (pt (i * tubeMesh s j) (j * W))] : Set (Pt 1)) ≤ W := by
  set x := (i : ℝ) * tubeMesh s j
  set y := (j : ℝ) * W
  let t := (Pt.lon z - a) / (x - a)
  have hxa : x - a ≠ 0 := abs_pos.mp (hs.trans_le ha)
  have h₁ : (1 - t) * a + t * x = Pt.lon z := by
    dsimp [t]
    field_simp
    ring
  have h₂ : (1 - t) * 0 + t * y = y + ((Pt.lon z - x) / (x - a)) * y := by
    dsimp [t]
    field_simp
    ring
  have hmem : g (pt (Pt.lon z) (y + ((Pt.lon z - x) / (x - a)) * y)) ∈
      line[ℝ, g (pt a 0), g (pt x y)] := by
    have he := g.toAffineEquiv.toAffineMap.apply_lineMap (pt a 0) (pt x y) t
    change g (AffineMap.lineMap (pt a 0) (pt x y) t) =
      AffineMap.lineMap (g (pt a 0)) (g (pt x y)) t at he
    rw [tube_lineMap_pt, h₁, h₂] at he
    exact he ▸ AffineMap.lineMap_mem_affineSpan_pair t (g (pt a 0)) (g (pt x y))
  have hd : |(Pt.lon z - x) / (x - a) * y| ≤ W / 2 := by
    rw [abs_mul, abs_div, div_mul_eq_mul_div, div_le_iff₀ (abs_pos.mpr hxa)]
    have hb := mul_le_mul_of_nonneg_right hz.1 (abs_nonneg y)
    have hc : tubeMesh s j / 2 * |y| ≤ W / 2 * s := by
      have hh : |(j : ℝ)| ≤ (j.natAbs : ℝ) + 1 := by rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      rw [show |y| = |(j : ℝ)| * W by rw [abs_mul, abs_of_nonneg hW]]
      unfold tubeMesh
      have hk : (0 : ℝ) < (j.natAbs : ℝ) + 1 := by positivity
      have hd' : |(j : ℝ)| / (1024 * ((j.natAbs : ℝ) + 1)) ≤ 1 :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hh, hk])
      calc
        _ = (W / 2 * s) * (|(j : ℝ)| / (1024 * ((j.natAbs : ℝ) + 1))) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hd'
    exact hb.trans (hc.trans (mul_le_mul_of_nonneg_left ha (by positivity)))
  refine (infDist_le_dist_of_mem hmem).trans ?_
  rw [g.dist_map, ← tube_pt_eta z]
  simp only [tube_lon_pt, tube_dist_same_lon]
  have he : trv z - (y + (Pt.lon z - x) / (x - a) * y) =
      (trv z - y) - (Pt.lon z - x) / (x - a) * y := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith only [hz.2, hd])

end FPPFluctuations.Tube
