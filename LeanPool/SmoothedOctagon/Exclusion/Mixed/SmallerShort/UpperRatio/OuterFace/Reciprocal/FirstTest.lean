/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.Bounds
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.Polynomials

/-! # The first reciprocal-shape test -/

@[expose] public section

namespace SmoothedOctagon

open Real Set

/-! ### The first test -/

/-- `(H₀)_rrr > 0`, from the coefficient bounds. -/
theorem ur_H0d3_pos {x c u r : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) (hr : 1 / x ≤ r) (hr2 : r ≤ 5 / 6) :
    0 < urH0d3 x c u r := by
  obtain ⟨he, he', -⟩ := ur_comp hx hx2 hc hc2 hu hu2
  obtain ⟨hW2, hW2', hW3, hW4⟩ := ur_Wb hx hx2 hc hc2 hu hu2
  obtain ⟨hr5, hZ2, -⟩ := ur_Zb hx hx2 hc hc2 hr
  have hZ0 : 0 < urZr x c r := by linarith
  have e1 : urH0d3 x c u r = ((3 * (7 - c) - 12 * (x - c) * r) * urW3 x c u -
      3 * (x - c) * urW2 x c u + (12 * (7 - c) * r - 30 * (x - c) * r ^ 2) * urW4 x c u) / 49 +
      2 * (x - c) ^ 3 * ((urZr x c r - 3) / urZr x c r ^ 4) := by
    unfold urH0d3 urWd2 urWd3
    have factor : 4 - urZr x c r / 2 = (7 - c - (x - c) * r) / 2 := by
      unfold urZr
      ring
    rw [factor]
    generalize urZr x c r = Z at hZ0 ⊢
    field_simp
    ring
  rw [e1]
  have hq : -(1 / 16) ≤ (urZr x c r - 3) / urZr x c r ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have bound := pow_le_pow_left₀ (by norm_num) hZ2 4
    linarith only [bound, hZ2]
  have he0 : 0 < x - c := lt_trans (by norm_num) he
  have he3 : (x - c) ^ 3 < (9 / 5) ^ 3 := pow_lt_pow_left₀ he' he0.le (by norm_num)
  have hpole : -(729 / 1000) < 2 * (x - c) ^ 3 * ((urZr x c r - 3) / urZr x c r ^ 4) := by
    have bound := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * (x - c) ^ 3)
    linarith only [bound, he3]
  have product_cap := mul_le_mul he'.le hr2 (by linarith only [hr5]) (by norm_num : (0 : ℝ) ≤ 9 / 5)
  have product_floor := mul_le_mul he.le hr5 (by norm_num : (0 : ℝ) ≤ 5 / 12) he0.le
  have hP1 : 0 < 3 * (7 - c) - 12 * (x - c) * r := by linarith only [product_cap, hc2]
  have hP1' : 3 * (7 - c) - 12 * (x - c) * r < 13 := by linarith only [product_floor, hc]
  have hP2 : 21 < 12 * (7 - c) * r - 30 * (x - c) * r ^ 2 := by
    have chord := mul_nonneg (sub_nonneg.mpr hr5) (sub_nonneg.mpr hr2)
    have bounded := mul_le_mul_of_nonneg_right he'.le (sq_nonneg r)
    have lower := mul_le_mul_of_nonneg_right (show (49 / 8 : ℝ) ≤ 7 - c by linarith only [hc2])
      (show 0 ≤ r by linarith only [hr5])
    nlinarith only [chord, bounded, lower, hr5]
  have t1 : -78 < (3 * (7 - c) - 12 * (x - c) * r) * urW3 x c u := by
    have lower := mul_lt_mul_of_pos_left hW3 hP1
    linarith only [lower, hP1']
  have t2 : 60 < -(3 * (x - c) * urW2 x c u) := by
    have lower := mul_lt_mul_of_pos_left (show (16 : ℝ) < -urW2 x c u by linarith only [hW2']) he0
    linarith only [lower, he]
  have t3 : 147 < (12 * (7 - c) * r - 30 * (x - c) * r ^ 2) * urW4 x c u := by
    have lower := mul_lt_mul_of_pos_right hP2 (show 0 < urW4 x c u by linarith only [hW4])
    linarith only [lower, hW4]
  linarith only [t1, t2, t3, hpole]

/-- `(H₀)_rr(1/x) > 1/2` (identities A). -/
theorem ur_H0d2_edge {x c u : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) :
    1 / 2 < urH0d2 x c u (1 / x) := by
  obtain ⟨he, he', -⟩ := ur_comp hx hx2 hc hc2 hu hu2
  obtain ⟨-, -, hZb, hZb', -⟩ := ur_Zb hx hx2 hc hc2 le_rfl
  have hx0 : 0 < x := by linarith
  have key : 392 * x ^ 2 * (1 + x) * ((-urELd2 x c u - (x - c) * urWd1 x c u (1 / x) / 49 +
      (4 - urZr x c (1 / x) / 2) * urWd2 x c u (1 / x) / 49) - 5 / 8) =
      (16 - 20 * u) * urPA0 (x - 2) (c - 5 / 8) / 64 +
        (20 * u - 15) * urPA1 (x - 2) (c - 5 / 8) / 20 := by
    unfold urELd2 urWd1 urWd2 urW1 urW2 urW3 urW4 urd1 urd2 urJ2 ssE0 urZr urPA0 urPA1
    field_simp
    ring
  have hA0 := ur_PA0_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hA1 := ur_PA1_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hpos : 0 < 392 * x ^ 2 * (1 + x) := by positivity
  have hQ : 0 < (-urELd2 x c u - (x - c) * urWd1 x c u (1 / x) / 49 +
      (4 - urZr x c (1 / x) / 2) * urWd2 x c u (1 / x) / 49) - 5 / 8 := by
    have : 0 < 392 * x ^ 2 * (1 + x) * ((-urELd2 x c u - (x - c) * urWd1 x c u (1 / x) / 49 +
        (4 - urZr x c (1 / x) / 2) * urWd2 x c u (1 / x) / 49) - 5 / 8) := by
      rw [key]; exact ur_affine_pos hu hu2 hA0 hA1 (by norm_num) (by norm_num)
    exact pos_of_mul_pos_right this hpos.le
  have hq : (urZr x c (1 / x) - 2) / urZr x c (1 / x) ^ 3 ≤ 1 / 27 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (urZr x c (1 / x) - 3)) (by linarith :
      (0 : ℝ) ≤ urZr x c (1 / x) + 6)]
  have he2 : (x - c) ^ 2 < 81 / 25 := by nlinarith
  have hpole : -(1 / 8) < 2 * (x - c) ^ 2 / urZr x c (1 / x) ^ 3 -
      (x - c) ^ 2 / urZr x c (1 / x) ^ 2 := by
    have e : 2 * (x - c) ^ 2 / urZr x c (1 / x) ^ 3 - (x - c) ^ 2 / urZr x c (1 / x) ^ 2 =
        -((x - c) ^ 2 * ((urZr x c (1 / x) - 2) / urZr x c (1 / x) ^ 3)) := by
      field_simp; ring
    rw [e]
    have hq0 : 0 ≤ (urZr x c (1 / x) - 2) / urZr x c (1 / x) ^ 3 :=
      div_nonneg (by linarith) (by positivity)
    nlinarith [mul_le_mul he2.le hq (by positivity) (by norm_num)]
  unfold urH0d2
  linarith only [hQ, hpole]

/-- `(H₀)_rr > 1/2` on the rectangle: it increases from its value at `r = 1/x`. -/
theorem ur_H0d2_gt {x c u r : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) (hr : 1 / x ≤ r) (hr2 : r ≤ 5 / 6) :
    1 / 2 < urH0d2 x c u r :=
  lt_of_lt_of_le (ur_H0d2_edge hx hx2 hc hc2 hu hu2)
    (ss_le_of_deriv hr (fun s hs => ur_hd_H0d2 (by linarith [(ur_Zb hx hx2 hc hc2 hs.1).2.1]))
      (fun s hs => (ur_H0d3_pos hx hx2 hc hc2 hu hu2 hs.1.le (hs.2.le.trans hr2)).le))

end SmoothedOctagon
