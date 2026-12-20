/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.Defs

/-! # Component bounds in reciprocal shape coordinates -/

@[expose] public section

namespace SmoothedOctagon

open Real Set

/-- Norm affinity: a value affine in `u` that is positive at `u = 3/4` and `u = 4/5`. -/
theorem ur_affine_pos {u P Q a b : ℝ} (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) (hP : 0 < P)
    (hQ : 0 < Q) (ha : 0 < a) (hb : 0 < b) : 0 < (16 - 20 * u) * P / a + (20 * u - 15) * Q / b := by
  rcases le_total u (31 / 40) with h | h
  · have h1 : 0 < (16 - 20 * u) * P / a := div_pos (mul_pos (by linarith) hP) ha
    have h2 : 0 ≤ (20 * u - 15) * Q / b := div_nonneg (mul_nonneg (by linarith) hQ.le) hb.le
    linarith
  · have h1 : 0 ≤ (16 - 20 * u) * P / a := div_nonneg (mul_nonneg (by linarith) hP.le) ha.le
    have h2 : 0 < (20 * u - 15) * Q / b := div_pos (mul_pos (by linarith) hQ) hb
    linarith

/-- Bounds on the components `x - c`, `d₁`, `d₂`, `E₀`, `J₂` on the rectangle. -/
theorem ur_comp {x c u : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) :
    5 / 4 < x - c ∧ x - c < 9 / 5 ∧ -5 / 4 < urd1 x c ∧ urd1 x c ≤ 11 / 20 ∧
      -3 < urd2 x c ∧ urd2 x c ≤ -19 / 72 ∧ -3 / 5 < ssE0 x u ∧ ssE0 x u < 0 ∧
      14 / 3 < urJ2 x u ∧ urJ2 x u < 6 := by
  have hS : 0 < 1 + x := by linarith
  have hi1 : 5 / 17 ≤ 1 / (1 + x) := by rw [le_div_iff₀ hS]; linarith
  have hi2 : 1 / (1 + x) ≤ 6 / 19 := by rw [div_le_iff₀ hS]; linarith
  have h1c : 0 ≤ 1 - c := by linarith
  have hx1 := mul_le_mul_of_nonneg_right hx h1c
  have hx3 := mul_le_mul_of_nonneg_right hx2 h1c
  have hcx : 1 + c - x ≤ 0 := by linarith
  have hx4 := mul_le_mul_of_nonpos_right hx hcx
  have hx5 := mul_le_mul_of_nonpos_right hx2 hcx
  have hu1 : u - 1 ≤ 0 := by linarith
  have hS1 := mul_le_mul_of_nonpos_right (show 19 / 6 ≤ 1 + x by linarith) hu1
  have hS2 := mul_le_mul_of_nonpos_right (show 1 + x ≤ 17 / 5 by linarith) hu1
  unfold urd1 urd2 urJ2 ssE0
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Bounds on the quartic coefficients of `W`: `-50 < W₂ < -16`, `W₃ > -6`, `W₄ > 7`. -/
theorem ur_Wb {x c u : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) :
    -50 < urW2 x c u ∧ urW2 x c u < -16 ∧ -6 < urW3 x c u ∧ 7 < urW4 x c u := by
  obtain ⟨-, -, hd1, hd1', hd2, hd2', hE, hE', hJ, hJ'⟩ := ur_comp hx hx2 hc hc2 hu hu2
  unfold urW2 urW3 urW4
  generalize urd1 x c = d1 at *
  generalize urd2 x c = d2 at *
  generalize urJ2 x u = J at *
  generalize ssE0 x u = E at *
  have hd1sq : d1 ^ 2 < 25 / 16 := by
    have upper : d1 < 5 / 4 := hd1'.trans_lt (by norm_num)
    calc
      d1 ^ 2 < (5 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hd1]) upper
      _ = 25 / 16 := by norm_num
  have hud1 : u * d1 ^ 2 ≤ 4 / 5 * (25 / 16) :=
    mul_le_mul hu2 hd1sq.le (sq_nonneg _) (by norm_num)
  have hud2 : 0 ≤ u * ((1 + 2 * c) * (-d2)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hud2' : u * ((1 + 2 * c) * (-d2)) ≤ 4 / 5 * (11 / 4 * 3) :=
    mul_le_mul hu2 (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hdE : 0 ≤ (-d2) * (-E) := mul_nonneg (by linarith) (by linarith)
  have hdE' : (-d2) * (-E) ≤ 3 * (3 / 5) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have hcJ : (9 / 4) * (14 / 3) ≤ (1 + 2 * c) * J :=
    mul_le_mul (by linarith) hJ.le (by norm_num) (by linarith)
  have hcJ' : (1 + 2 * c) * J ≤ 11 / 4 * 6 :=
    mul_le_mul (by linarith) hJ'.le (by linarith) (by norm_num)
  have hP : -(2 * (4 / 5) * 3 + 6) < 2 * u * d2 - J := by nlinarith
  have hP' : 2 * u * d2 - J < 0 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · rcases le_total 0 d1 with h | h
    · have : d1 * (2 * u * d2 - J) ≥ 11 / 20 * (2 * u * d2 - J) := by nlinarith
      linarith
    · nlinarith
  · have hS : 283 / 36 ≤ (1 + x) ^ 2 - (1 + x) + 1 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (sq_nonneg d2), mul_pos (by linarith : 0 < J)
      (by linarith : 0 < -d2)]

/-- `5/12 ≤ 1/x ≤ r`, `Z ≥ 2` and the edge value `7/3 ≤ Z(1/x) ≤ 8/3`. -/
theorem ur_Zb {x c r : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hr : 1 / x ≤ r) :
    5 / 12 ≤ r ∧ 2 ≤ urZr x c r ∧ 7 / 3 ≤ urZr x c (1 / x) ∧ urZr x c (1 / x) ≤ 8 / 3 ∧
      urZr x c (1 / x) ≤ urZr x c r := by
  have hx0 : 0 < x := by linarith
  have h1 : 5 / 12 ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
  have h2 : 1 / x ≤ 6 / 13 := by rw [div_le_iff₀ hx0]; linarith
  have hZb : urZr x c (1 / x) = 2 + c * (1 - 1 / x) := by unfold urZr; field_simp; ring
  have hmono : urZr x c (1 / x) ≤ urZr x c r := by
    unfold urZr; nlinarith
  refine ⟨h1.trans hr, ?_, ?_, ?_, hmono⟩
  · refine le_trans ?_ hmono
    rw [hZb]; nlinarith
  · rw [hZb]; nlinarith
  · rw [hZb]; nlinarith

end SmoothedOctagon
