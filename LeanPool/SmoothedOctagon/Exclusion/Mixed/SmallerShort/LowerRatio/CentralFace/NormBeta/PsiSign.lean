/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.NormBeta.PolynomialData

/-!
# The central-face norm derivative at the lower beta endpoint

The shifted polynomial certificate gives the sign of `-Ψ` on the box used in the lower-ratio window.
-/

@[expose] public section

namespace SmoothedOctagon

open Set Real

theorem lrcPphis_pos {t s : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s)
    (hs1 : s ≤ (1 / 6 : ℝ)) :
    (0 : ℝ) ≤ lrcPphis t s := by
  unfold lrcPphis
  have q0 := hs1
  have q1 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s)
  have q2 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 2)
  have q3 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 3)
  have q4 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 4)
  have q5 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 5)
  have q6 := (by positivity : (0 : ℝ) ≤ t)
  have q7 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t)
  have q8 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s)
  have q9 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q10 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 3)
  have q11 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 4)
  have q12 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 5)
  have q13 := (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q14 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q15 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s)
  have q16 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q17 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 3)
  have q18 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 4)
  have q19 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 5)
  have q20 := (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q21 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q22 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s)
  have q23 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q24 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 3)
  have q25 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 4)
  have q26 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 5)
  have q27 := (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q28 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q29 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s)
  have q30 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 2)
  have q31 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 3)
  have q32 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q33 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 5)
  have q34 := (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q35 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q36 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s)
  have q37 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 2)
  have q38 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 3)
  have q39 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 4)
  have q40 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 5)
  have q41 := (by positivity : (0 : ℝ) ≤ t ^ 6)
  have q42 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6)
  have q43 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s)
  have q44 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 2)
  have q45 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 3)
  have q46 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 4)
  have q47 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 5)
  have q48 := (by positivity : (0 : ℝ) ≤ t ^ 7)
  have q49 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7)
  have q50 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s)
  have q51 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 2)
  have q52 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 3)
  have q53 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 4)
  have q54 := (by positivity : (0 : ℝ) ≤ t ^ 8)
  have q55 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8)
  have q56 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8 * s)
  have q57 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 2)
  have q58 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 3)
  have q59 := (by positivity : (0 : ℝ) ≤ t ^ 9)
  have q60 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 9)
  have q61 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 9 * s)
  have q62 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 9 * s ^ 2)
  have q63 := (by positivity : (0 : ℝ) ≤ t ^ 10)
  have q64 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 10)
  have q65 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 10 * s)
  have q66 := (by positivity : (0 : ℝ) ≤ t ^ 11)
  have q67 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 11)
  linarith only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36,
    q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55,
    q56, q57, q58, q59, q60, q61, q62, q63, q64, q65, q66, q67]

theorem lrcPphix_eq (x a : ℝ) : lrcPphix x a = lrcPphis (x - 41 / 25) (a - 1) := by
  unfold lrcPphix lrcPphis
  ring

theorem lrc_H_sep {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : 0 < a + b) :
    lrcR2u x a b + (lrcT x a b - 2) * lrcwu x a b =
      (a ^ 2 - 4 * a * x + 5 * x ^ 2 + 2 * x) * (a + b) / (a * lrcK x a) +
        (2 * x - a) * ((1 + x) ^ 3 - 2 * lroD0 x a) / (a * lrcK x a) +
          lroD0 x a * (lroD0 x a - (1 + x) ^ 3) / (a * lrcK x a * (a + b)) := by
  have hK : lrcK x a ≠ 0 := by unfold lrcK; positivity
  have hD : ssDg x b a = lroD0 x a - 2 * (x - a) * (a + b) := by unfold ssDg lroD0; ring
  simp only [lrcR2u, lrcwu, lrcT, lrcd, lrcL, hD]
  have : a + b ≠ 0 := hab.ne'
  unfold lrcK at hK ⊢
  field_simp
  ring

theorem lrcPphi_id {x a : ℝ} (hx : 41 / 25 ≤ x) (ha : 1 ≤ a) :
    -(lrcGu x (3 / 4) - 7 / 96 * (lrcR2u x a (x + (a - 1) / 2) + (lrcT x a (x + (a - 1) / 2)
      - 2) * lrcwu x a (x + (a - 1) / 2))) = lrcPphix x a / ((a) * (x) ^ 2 * (2 * x + 3 * a
      - 1) * (x + 2) ^ 2 * (x * (x + 2) + a ^ 2) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hS : 1 + x ≠ 0 := by linarith
  have hx2' : x + 2 ≠ 0 := by linarith
  have hKn : x * (x + 2) + a ^ 2 ≠ 0 := by positivity
  have hsum : 0 < a + (x + (a - 1) / 2) := by linarith
  rw [lrc_H_sep hx0 ha0 hsum]
  simp only [lrcGu, lrcv, lrcE, lrcK, lroD0, lrcPphix]
  rw [show a + (x + (a - 1) / 2) = (2 * x + 3 * a - 1) / 2 by ring]
  have hB : 2 * x + 3 * a - 1 ≠ 0 := by linarith
  generalize hBq : 2 * x + 3 * a - 1 = Bq at hB ⊢
  field_simp
  subst hBq
  ring

end SmoothedOctagon
