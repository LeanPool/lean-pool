/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.NormBeta.PolynomialData

/-!
# Lower-ratio central-face beta derivative bounds

The three polynomial signs bound the beta derivatives and the common quantity `Q₀`.
-/

@[expose] public section

namespace SmoothedOctagon

open Set Real

theorem lrc_R1b_eq {x a b u : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : 0 < a + b) :
    lrcR1b x a b u = lrcR1bf x a b u := by
  have hK : lrcK x a ≠ 0 := by unfold lrcK; positivity
  have hS : 1 + x ≠ 0 := by linarith
  have hab0 : a + b ≠ 0 := hab.ne'
  have hD : ssDg x b a = lroD0 x a - 2 * (x - a) * (a + b) := by unfold ssDg lroD0; ring
  simp only [lrcR1b, lrcR2b, lrcTb, lrcwb, lrcdb, lrcw, lrcT, lrcd, lrcL, lrcv, lrcE,
    lrcR1bf, lrcQ0, hD]
  unfold lrcK at hK ⊢
  field_simp
  ring

theorem lrcPb0s_pos {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s) (hs1 : s
  ≤ (1 / 6 : ℝ)) :
    (0 : ℝ) ≤ lrcPb0s t s := by
  unfold lrcPb0s
  have q0 := hs1
  have q1 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s)
  have q2 := (by positivity : (0 : ℝ) ≤ s ^ 3)
  have q3 := (by positivity : (0 : ℝ) ≤ s ^ 4)
  have q4 := (by positivity : (0 : ℝ) ≤ s ^ 5)
  have q5 := (by positivity : (0 : ℝ) ≤ s ^ 6)
  have q6 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 6)
  have q7 := (by positivity : (0 : ℝ) ≤ t)
  have q8 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t)
  have q9 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s)
  have q10 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ s ^ 3)
  have q11 := (by positivity : (0 : ℝ) ≤ t * s ^ 4)
  have q12 := (by positivity : (0 : ℝ) ≤ t * s ^ 5)
  have q13 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ s ^ 6)
  have q14 := (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q15 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q16 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s)
  have q17 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q18 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 4)
  have q19 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t * s ^ 5)
  have q20 := (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q21 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s)
  have q22 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s)
  have q23 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q24 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 4)
  have q25 := (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q26 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s)
  have q27 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s)
  have q28 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 3)
  have q29 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q30 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s)
  have q31 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q32 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s)
  have q33 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6)
  linarith only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33]

theorem lrcPb0x_eq (x a : ℝ) : lrcPb0x x a = lrcPb0s (x - 41 / 25) (a - 1) := by
  unfold lrcPb0x lrcPb0s
  ring

theorem lrcPb0_id {x a : ℝ} (hx : 41 / 25 ≤ x) (ha : 1 ≤ a) :
    lrcR2b x a x (3 / 4) - 1 / 40 - 1 / 1000 = lrcPb0x x a / ((a) * (x + a) ^ 2 * (x * (x
      + 2) + a ^ 2) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hS : 1 + x ≠ 0 := by linarith
  have hx2' : x + 2 ≠ 0 := by linarith
  have hKn : x * (x + 2) + a ^ 2 ≠ 0 := by positivity
  have hax : a + x ≠ 0 := by linarith
  have hxa : x + a ≠ 0 := by linarith
  simp only [lrcR2b, lrcwb, lrcdb, lrcd, lrcL, lrcE, ssDg, lrcK, lrcPb0x]
  field_simp
  ring

theorem lrcPb1s_pos {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s) (hs1 : s
  ≤ (1 / 6 : ℝ)) :
    (0 : ℝ) ≤ lrcPb1s t s := by
  unfold lrcPb1s
  nlinarith [hs1,
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 2),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 3),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 4),
    (by positivity : (0 : ℝ) ≤ t),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s),
    (by positivity : (0 : ℝ) ≤ t * s ^ 3),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 3),
    (by positivity : (0 : ℝ) ≤ t ^ 2),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s),
    mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t * s ^ 3),
    (by positivity : (0 : ℝ) ≤ t ^ 3),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3),
    (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2),
    (by positivity : (0 : ℝ) ≤ t ^ 4),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4)]

theorem lrcPb1x_eq (x a : ℝ) : lrcPb1x x a = lrcPb1s (x - 41 / 25) (a - 1) := by
  unfold lrcPb1x lrcPb1s
  ring

theorem lrcPb1_id {x a : ℝ} (hx : 41 / 25 ≤ x) (ha : 1 ≤ a) :
    lrcR1bf x a x (19 / 25) - 1 / 40 - 1 / 1000 = lrcPb1x x a / ((a) * (x + a) ^ 2 * (x * (x
      + 2) + a ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hS : 1 + x ≠ 0 := by linarith
  have hx2' : x + 2 ≠ 0 := by linarith
  have hKn : x * (x + 2) + a ^ 2 ≠ 0 := by positivity
  have hax : a + x ≠ 0 := by linarith
  have hxa : x + a ≠ 0 := by linarith
  simp only [lrcR1bf, lrcQ0, lroD0, lrcK, lrcPb1x]
  field_simp
  ring

theorem lrcPQs_pos {t s : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s)
    (hs1 : s ≤ (1 / 6 : ℝ)) :
    (0 : ℝ) ≤ lrcPQs t s := by
  unfold lrcPQs
  nlinarith [hs1,
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 2),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 3),
    (by positivity : (0 : ℝ) ≤ t),
    (by positivity : (0 : ℝ) ≤ t * s),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 2),
    (by positivity : (0 : ℝ) ≤ t ^ 2),
    (by positivity : (0 : ℝ) ≤ t ^ 2 * s),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s),
    (by positivity : (0 : ℝ) ≤ t ^ 3),
    (by positivity : (0 : ℝ) ≤ t ^ 3 * s),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s),
    (by positivity : (0 : ℝ) ≤ t ^ 4),
    (by positivity : (0 : ℝ) ≤ t ^ 4 * s)]

theorem lrcPQx_eq (x a : ℝ) : lrcPQx x a = lrcPQs (x - 41 / 25) (a - 1) := by
  unfold lrcPQx lrcPQs
  ring

theorem lrcPQ_id {x a : ℝ} (hx : 41 / 25 ≤ x) (ha : 1 ≤ a) :
    lrcQ0 x a (19 / 25) - 3 / 2 * a = lrcPQx x a / ((a) * (x * (x + 2) + a ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hS : 1 + x ≠ 0 := by linarith
  have hx2' : x + 2 ≠ 0 := by linarith
  have hKn : x * (x + 2) + a ^ 2 ≠ 0 := by positivity
  simp only [lrcQ0, lroD0, lrcK, lrcPQx]
  field_simp
  ring

end SmoothedOctagon
