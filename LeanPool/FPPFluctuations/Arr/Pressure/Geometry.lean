/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Pressure.Defs
import LeanPool.FPPFluctuations.Tube.Geometry

/-! # Geometry of the cells used in the pressure estimate -/

@[expose] public section

noncomputable section

open Set
open FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.Arr

/-- The spatial cell of width `h` and index `j`. -/
def pressureCell (h : ℝ) (j : ℤ) := Icc (h * j - h / 2) (h * j + h / 2)

theorem pressureCell_zero (h : ℝ) : pressureCell h 0 = Icc (-h / 2) (h / 2) := by
  simp [pressureCell, neg_div]

theorem pressureCell_nonempty {h : ℝ} (hh : 0 ≤ h) (j : ℤ) :
    (pressureCell h j).Nonempty :=
  nonempty_Icc.mpr (by linarith)

theorem pressureCell_abs_sub {h x : ℝ} {j : ℤ} (hx : x ∈ pressureCell h j) :
    |x - h * j| ≤ h / 2 :=
  abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

theorem pressureCell_displacement {h x y : ℝ} {i j : ℤ}
    (hx : x ∈ pressureCell h i) (hy : y ∈ pressureCell h j) :
    |(y - x) - h * ((j - i : ℤ) : ℝ)| ≤ h := by
  rw [Int.cast_sub, show y - x - h * ((j : ℝ) - i) = (y - h * j) - (x - h * i) by ring]
  exact (abs_sub _ _).trans (by linarith only [pressureCell_abs_sub hx, pressureCell_abs_sub hy])

theorem pressureCell_dist_le {a t W h B x y : ℝ} {i j : ℤ} (ha : 0 ≤ a) (hW : 0 ≤ W)
    (hx : x ∈ pressureCell h i) (hy : y ∈ pressureCell h j) (hw : h * W ≤ a)
    (hj : |((j - i : ℤ) : ℝ)| * h * W ≤ B * a) :
    dist (pt t (x * W)) (pt (t + a) (y * W)) ≤ (B + 2) * a := by
  have hd := abs_sub_le (y - x) (h * ((j - i : ℤ) : ℝ)) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ h from
    (abs_nonneg _).trans (pressureCell_displacement hx hy)), mul_comm h |((j - i : ℤ) : ℝ)|] at hd
  have ht := mul_le_mul_of_nonneg_right
    (hd.trans (add_le_add_left (pressureCell_displacement hx hy) _)) hW
  rw [add_mul] at ht
  have hb := (tube_dist_bounds (pt t (x * W)) (pt (t + a) (y * W))).2.2
  rw [tube_lon_pt, tube_lon_pt, tube_trv_pt, tube_trv_pt, abs_sub_comm t,
    add_sub_cancel_left, abs_of_nonneg ha, ← sub_mul, abs_mul, abs_sub_comm x y, abs_of_nonneg hW]
      at hb
  linarith only [ht, hw, hj, hb]

theorem pressureCell_dist_ge {t a W h x y : ℝ} {i j : ℤ} (hh : 0 ≤ h) (hW : 0 ≤ W)
    (hx : x ∈ pressureCell h i) (hy : y ∈ pressureCell h j) :
    |((j - i : ℤ) : ℝ)| * h * W - h * W ≤ dist (pt t (x * W)) (pt (t + a) (y * W)) := by
  have hg := abs_sub_le (h * ((j - i : ℤ) : ℝ)) (y - x) 0
  rw [sub_zero, sub_zero, abs_sub_comm (h * _), abs_mul, abs_of_nonneg hh,
    mul_comm h |((j - i : ℤ) : ℝ)|] at hg
  have ht := mul_le_mul_of_nonneg_right
    (hg.trans (add_le_add_left (pressureCell_displacement hx hy) _)) hW
  rw [add_mul] at ht
  have hb := (tube_dist_bounds (pt t (x * W)) (pt (t + a) (y * W))).2.1
  rw [tube_trv_pt, tube_trv_pt, ← sub_mul, abs_mul, abs_sub_comm x y, abs_of_nonneg hW] at hb
  linarith only [ht, hb]

theorem pressure_width_le {L A d : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (hA : A ≤ d ^ 2 * L) : arrW L A ≤ d * L := by
  unfold arrW
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hd hL.le, ?_⟩
  calc
    _ ≤ L * (d ^ 2 * L) := mul_le_mul_of_nonneg_left hA hL.le
    _ = _ := by ring

/-- At bounded center slope, the chord excess grows at least linearly in the
jump index after dividing by the fluctuation scale. -/
theorem pressure_chord_excess {L A r h B x y : ℝ} {j : ℤ}
    (hL : 0 < L) (hA : 0 < A) (hr : 0 < r) (hh : 0 < h) (hB : 0 < B)
    (hx : x ∈ pressureCell h 0) (hy : y ∈ pressureCell h j)
    (hw : h * arrW L A ≤ r * L) (hj : |(j : ℝ)| * h * arrW L A ≤ B * (r * L)) :
    h ^ 2 / (2 * (B + 2) * r) * (|(j : ℝ)| - 2) ≤
      (dist (pt 0 (x * arrW L A)) (pt (r * L) (y * arrW L A)) - r * L) / A := by
  have hW : 0 ≤ arrW L A := Real.sqrt_nonneg _
  have hs : 0 < r * L := mul_pos hr hL
  have hd := pressureCell_dist_le (t := 0) hs.le hW hx hy hw
    (by simpa only [sub_zero] using hj)
  rw [zero_add] at hd
  have hchord := tube_lon_add_le_dist
    (by simpa only [tube_lon_pt, sub_zero] using hs) hd
  rw [tube_lon_pt, tube_lon_pt, tube_trv_pt, tube_trv_pt, sub_zero, ← sub_mul,
    mul_pow, show arrW L A ^ 2 = L * A from Real.sq_sqrt (mul_nonneg hL.le hA.le)] at hchord
  have hchord' : (y - x) ^ 2 / (2 * (B + 2) * r) ≤
      (dist (pt 0 (x * arrW L A)) (pt (r * L) (y * arrW L A)) - r * L) / A := by
    apply (le_div_iff₀ hA).mpr
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    convert hchord using 2
    field_simp [hL.ne', hr.ne', show B + 2 ≠ 0 by positivity]
  refine le_trans ?_ hchord'
  have hdisp := pressureCell_displacement hx hy
  rw [sub_zero] at hdisp
  have hg := abs_sub_le (h * (j : ℝ)) (y - x) 0
  rw [sub_zero, sub_zero, abs_sub_comm (h * _), abs_mul, abs_of_pos hh] at hg
  have hlin : |(j : ℝ)| ≤ |y - x| / h + 1 := by
    have hb : |(j : ℝ)| ≤ (h + |y - x|) / h :=
      (le_div_iff₀ hh).mpr (by nlinarith only [hdisp, hg])
    rwa [add_div, div_self hh.ne', add_comm] at hb
  have hsq : |(j : ℝ)| - 2 ≤ ((y - x) / h) ^ 2 := by
    rw [← sq_abs ((y - x) / h), abs_div, abs_of_pos hh]
    nlinarith only [hlin, sq_nonneg (|y - x| / h - 1 / 2)]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := mul_le_mul_of_nonneg_left hsq (sq_nonneg h)
  rwa [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hh.ne')] at he

end FPPFluctuations.Arr
