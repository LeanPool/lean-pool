/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.Clearing
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.HighRatio.LowerShape.TerminalFace
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.HighRatio.LowerShape.Scale
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.HighRatio.LowerShape.Expansion

/-!
# The high-ratio lower-shape sign

At the lower shape `k₀ = 29t²/4`, the cleared residual is positive.
The incoming majorant `V_L ≥ V_G` gives a polynomial residual `S`.
Its negative scale derivative increases with scale and order gap, and its
corner value is at least `500`. Hence `S` decreases with scale and its
minimum lies on the terminal face `h = 1/4`, where `S ≥ 1`.
The negative incoming-norm coefficient transfers positivity back to `V_G`.

`hrlS` defines the cleared residual, `hrl_scale_link` identifies its duration
coefficients, and `hrl_lower_pos` gives the sign used by the large-gap exclusion.
-/

@[expose] public section
namespace SmoothedOctagon

/-- **The link**: clearing the denominators of `V_L`, `L₊` and `F_ℓ`,
`24(q + 1)WD · nsfComb 4 1 t x (29t²/4) q V_L L₊ F_ℓ = S`. -/
theorem hrl_link (t x q : ℝ) (hq : 0 < q) (hx : 0 < x) :
    24 * (q + 1) * (1 + x) * (17 * x + 76) *
        nsfComb 4 1 t x (29 / 4 * t ^ (2 : ℕ)) q (hrlVL t x) (nsrLp q) (nsrFl t x q)
          = hrlS t x q := by
  have hW : (1 : ℝ) + x ≠ 0 := by positivity
  have hD : (17 : ℝ) * x + 76 ≠ 0 := by positivity
  have hq1 : q + 1 ≠ 0 := by positivity
  have hq0 : q ≠ 0 := hq.ne'
  have hA : nsfCv 4 1 t x (29 / 4 * t ^ (2 : ℕ)) q = 4 * (1 + x) * (hrlA0 t x * q ^ (0 : ℕ)
    + hrlA1 t x * q ^ (1 : ℕ) + hrlA2 t x * q ^ (2 : ℕ) + hrlA3 t x * q ^ (3 : ℕ) + hrlA4 t x
    * q ^ (4 : ℕ)) := by
    unfold nsfCv nsrNv nsfTPv hrlA0 hrlA1 hrlA2 hrlA3 hrlA4; ring
  have hC : nsfComb 4 1 t x (29 / 4 * t ^ (2 : ℕ)) q 0 0 0 =
      (hrlCs0 t x * q ^ (0 : ℕ) + hrlCs1 t x * q ^ (1 : ℕ) + hrlCs2 t x * q ^ (2 : ℕ)
        + hrlCs3 t x * q ^ (3 : ℕ) + hrlCs4 t x * q ^ (4 : ℕ) + hrlCs5 t x * q ^ (5 : ℕ)) - 4
        * q * (1 + x) ^ (2 : ℕ) - 4 * (t + x) ^ (2 : ℕ) * q ^ (2 : ℕ) := by
    unfold nsfComb nsfTP nsfKt nsfHt nsfE0 nsrN hrlCs0 hrlCs1 hrlCs2 hrlCs3 hrlCs4 hrlCs5; ring
  have hB : nsfCL 4 t x (29 / 4 * t ^ (2 : ℕ)) q * (q - 1) =
      -4 * q ^ (2 : ℕ) * (t + x) * (1 + x) * ((hrlBs0 t x * q ^ (0 : ℕ) + hrlBs1 t x * q ^ (1
        : ℕ) + hrlBs2 t x * q ^ (2 : ℕ) + hrlBs3 t x * q ^ (3 : ℕ)) - 1) := by
    unfold nsfCL nsrNL hrlBs0 hrlBs1 hrlBs2 hrlBs3; ring
  have hV : hrlVL t x = hrlVn t x / (24 * (17 * x + 76) * (1 + x) ^ (2 : ℕ)) := by
    unfold hrlVL hrlVn; field_simp; ring
  rw [nsf_comb_dec, hA, hC, hV]
  have hL : nsrLp q * nsfCL 4 t x (29 / 4 * t ^ (2 : ℕ)) q =
      (q ^ (2 : ℕ) + 10 * q + 1) / (6 * q * (q + 1)) * (nsfCL 4 t x (29 / 4 * t ^ (2 : ℕ)) q
        * (q - 1)) := by
    unfold nsrLp; field_simp
  rw [hL, hB]
  unfold nsrFl hrlS
  field_simp
  ring

theorem hrl_St_face0 (x : ℝ) : hrlSt0 (3 / 8) x = hrlCF0 x := by
  unfold hrlSt0 hrlCF0; ring

theorem hrl_St_face1 (x : ℝ) : hrlSt1 (3 / 8) x = hrlCF1 x := by
  unfold hrlSt1 hrlCF1; ring

theorem hrl_St_face2 (x : ℝ) : hrlSt2 (3 / 8) x = hrlCF2 x := by
  unfold hrlSt2 hrlCF2; ring

theorem hrl_St_face3 (x : ℝ) : hrlSt3 (3 / 8) x = hrlCF3 x := by
  unfold hrlSt3 hrlCF3; ring

theorem hrl_St_face4 (x : ℝ) : hrlSt4 (3 / 8) x = hrlCF4 x := by
  unfold hrlSt4 hrlCF4; ring

theorem hrl_St_face5 (x : ℝ) : hrlSt5 (3 / 8) x = hrlCF5 x := by
  unfold hrlSt5 hrlCF5; ring

theorem hrl_St_face6 (x : ℝ) : hrlSt6 (3 / 8) x = hrlCF6 x := by
  unfold hrlSt6 hrlCF6; ring

private theorem scale_row0_link (h j : ℝ) :
    128 * hrlSt0 ((1 - h) / 2) (h + j) = HighRatioScale.row0 h j := by
  unfold hrlSt0 HighRatioScale.row0
  ring

private theorem scale_row1_link (h j : ℝ) :
    128 * hrlSt1 ((1 - h) / 2) (h + j) = HighRatioScale.row1 h j := by
  unfold hrlSt1 HighRatioScale.row1
  ring

private theorem scale_row2_link (h j : ℝ) :
    128 * hrlSt2 ((1 - h) / 2) (h + j) = HighRatioScale.row2 h j := by
  unfold hrlSt2 HighRatioScale.row2
  ring

private theorem scale_row3_link (h j : ℝ) :
    128 * hrlSt3 ((1 - h) / 2) (h + j) = HighRatioScale.row3 h j := by
  unfold hrlSt3 HighRatioScale.row3
  ring

private theorem scale_row4_link (h j : ℝ) :
    128 * hrlSt4 ((1 - h) / 2) (h + j) = HighRatioScale.row4 h j := by
  unfold hrlSt4 HighRatioScale.row4
  ring

private theorem scale_row5_link (h j : ℝ) :
    128 * hrlSt5 ((1 - h) / 2) (h + j) = HighRatioScale.row5 h j := by
  unfold hrlSt5 HighRatioScale.row5
  ring

private theorem scale_row6_link (h j : ℝ) :
    128 * hrlSt6 ((1 - h) / 2) (h + j) = HighRatioScale.row6 h j := by
  unfold hrlSt6 HighRatioScale.row6
  ring

theorem hrl_scale_link (h j y : ℝ) :
    128 * hrlS ((1 - h) / 2) (h + j) (1 + y) = HighRatioScale.value h j y := by
  rw [hrl_S_split]
  unfold HighRatioScale.value
  linear_combination scale_row0_link h j + y * scale_row1_link h j +
    y ^ 2 * scale_row2_link h j + y ^ 3 * scale_row3_link h j +
    y ^ 4 * scale_row4_link h j + y ^ 5 * scale_row5_link h j + y ^ 6 * scale_row6_link h j

theorem hrl_h_reduce {h j y : ℝ} (h0 : 1 / 5 ≤ h) (h1 : h ≤ 1 / 4)
    (j0 : 1 / 30 ≤ j) (j1 : j ≤ 5 / 28) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 4) :
    hrlS (3 / 8) (1 / 4 + j) (1 + y) ≤ hrlS ((1 - h) / 2) (h + j) (1 + y) := by
  have he0 := hrl_scale_link (1 / 4) j y
  have he1 := hrl_scale_link h j y
  have hm := HighRatioScale.scale_reduce h0 h1 j0 (by linarith only [j1]) y0 y1
  norm_num only at he0
  linarith only [he0, he1, hm]

private theorem hrl_face_link (x y : ℝ) : hrlS (3 / 8) x (1 + y) = hrlP x y := by
  rw [hrl_S_split, hrl_St_face0, hrl_St_face1, hrl_St_face2, hrl_St_face3, hrl_St_face4,
    hrl_St_face5, hrl_St_face6]
  unfold hrlP
  ring

/-- **The high-ratio lower-shape sign**: on the high-ratio
large-gap domain, the combined residual at `k₀ = 29t²/4` with `v_G`, `L₊`, `F_ℓ` is positive. The
negative `v`-coefficient (`nsf_LGB_Cv`) is supplied by the caller. -/
theorem hrl_lower_pos {t x q : ℝ} (ht0 : 3 / 8 ≤ t) (ht1 : t < 2 / 5) (hj : 1 / 30 ≤ 2 * t + x - 1)
    (hjh : 7 * x < 12 * (1 - 2 * t)) (hq : 1 ≤ q) (hqs : q * (4 * t + 2 * x - 1) ≤ 1 + x)
    (hCv : nsfCv 4 1 t x (29 / 4 * t ^ (2 : ℕ)) q < 0) :
    0 < nsfComb 4 1 t x (29 / 4 * t ^ (2 : ℕ)) q (nsfVG t x) (nsrLp q) (nsrFl t x q) := by
  have hx : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  -- `y(1 + 2j) ≤ h - j`
  have hy : (q - 1) * (1 + 2 * (2 * t + x - 1)) ≤ (1 - 2 * t) - (2 * t + x - 1) := by nlinarith
  have hy1 : q - 1 ≤ 1 / 4 := by nlinarith
  have hS : 0 < hrlS t x q := by
    have red := hrl_h_reduce (h := 1 - 2 * t) (j := 2 * t + x - 1) (y := q - 1)
      (by linarith only [ht1]) (by linarith only [ht0]) hj
      (by linarith only [ht0, hjh]) (by linarith only [hq]) hy1
    have he : hrlS ((1 - (1 - 2 * t)) / 2) (1 - 2 * t + (2 * t + x - 1)) (1 + (q - 1)) =
        hrlS t x q := by congr 1 <;> ring
    rw [he, hrl_face_link] at red
    have face := hrl_face (x := 1 / 4 + (2 * t + x - 1)) (y := q - 1)
      (by linarith only [hj]) (by linarith only [ht0, hjh])
      (by linarith only [hq]) (by nlinarith only [hy, ht0])
    linarith only [red, face]
  rw [← hrl_link t x q hq0 hx] at hS
  have hL : 0 < nsfComb 4 1 t x (29 / 4 * t ^ (2 : ℕ)) q (hrlVL t x) (nsrLp q) (nsrFl t x q) :=
    pos_of_mul_pos_right hS (by positivity)
  have e := nsf_comb_sub_v 4 1 t x (29 / 4 * t ^ (2
    : ℕ)) q (nsfVG t x) (hrlVL t x) (nsrLp q) (nsrFl t x q)
  have := hrl_VG_le_VL hx.le (by linarith : t ≤ 1)
  have : 0 ≤ (nsfVG t x - hrlVL t x) * nsfCv 4 1 t x (29 / 4 * t ^ (2 : ℕ)) q :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hCv.le
  linarith

end SmoothedOctagon
