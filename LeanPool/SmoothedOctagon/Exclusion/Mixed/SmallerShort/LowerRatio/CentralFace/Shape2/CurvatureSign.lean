/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.Shape2.CurvaturePolynomials

import Mathlib.Tactic.Linarith -- shake: keep
import Mathlib.Tactic.Positivity -- shake: keep

/-! # Sign of the lower-ratio central-face curvature polynomial -/

@[expose] public section

namespace SmoothedOctagon

theorem lrcPcs_pos {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s) (hs1 : s
  ≤ (31 / 200 : ℝ)) :
    (0 : ℝ) ≤ lrcPcs t s := by
  unfold lrcPcs
  have q0 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 11)
  have q1 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 9 * s ^ 2)
  have q2 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 4)
  have q3 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 6)
  have q4 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 7)
  have q5 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 9)
  have q6 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 11)
  have q7 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 10)
  have q8 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 2)
  have q9 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 4)
  have q10 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 5)
  have q11 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 7)
  have q12 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 9)
  have q13 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 9)
  have q14 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 2)
  have q15 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 4)
  have q16 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 7)
  have q17 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 9)
  have q18 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 8)
  have q19 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 2)
  have q20 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q21 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q22 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 6)
  have q23 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 7)
  have q24 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 7)
  have q25 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 2)
  have q26 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 4)
  have q27 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 6)
  have q28 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 7)
  have q29 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 6)
  have q30 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 2)
  have q31 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 4)
  have q32 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 6)
  have q33 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q34 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q35 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 4)
  have q36 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q37 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q38 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 4)
  have q39 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q40 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q41 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q42 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s)
  have q43 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t)
  have q44 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s)
  have q45 := ht1
  have q46 := (by positivity : (0 : ℝ) ≤ t ^ 11 * s)
  have q47 := (by positivity : (0 : ℝ) ≤ t ^ 10 * s)
  have q48 := (by positivity : (0 : ℝ) ≤ t ^ 9 * s ^ 3)
  have q49 := (by positivity : (0 : ℝ) ≤ t ^ 9 * s)
  have q50 := (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 3)
  have q51 := (by positivity : (0 : ℝ) ≤ t ^ 8 * s)
  have q52 := (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 5)
  have q53 := (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 3)
  have q54 := (by positivity : (0 : ℝ) ≤ t ^ 7 * s)
  have q55 := (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 5)
  have q56 := (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 3)
  have q57 := (by positivity : (0 : ℝ) ≤ t ^ 6 * s)
  have q58 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 7)
  have q59 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 5)
  have q60 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 3)
  have q61 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s)
  have q62 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 7)
  have q63 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 6)
  have q64 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q65 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 3)
  have q66 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s)
  have q67 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 9)
  have q68 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 7)
  have q69 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 6)
  have q70 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 4)
  have q71 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 3)
  have q72 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s)
  have q73 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 9)
  have q74 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 6)
  have q75 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 4)
  have q76 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 3)
  have q77 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s)
  have q78 := (by positivity : (0 : ℝ) ≤ t * s ^ 11)
  have q79 := (by positivity : (0 : ℝ) ≤ t * s ^ 9)
  have q80 := (by positivity : (0 : ℝ) ≤ t * s ^ 6)
  have q81 := (by positivity : (0 : ℝ) ≤ t * s ^ 4)
  have q82 := (by positivity : (0 : ℝ) ≤ t * s ^ 3)
  have q83 := (by positivity : (0 : ℝ) ≤ t * s)
  have q84 := (by positivity : (0 : ℝ) ≤ s ^ 11)
  have q85 := (by positivity : (0 : ℝ) ≤ s ^ 9)
  have q86 := (by positivity : (0 : ℝ) ≤ s ^ 6)
  have q87 := (by positivity : (0 : ℝ) ≤ s ^ 4)
  have q88 := (by positivity : (0 : ℝ) ≤ s ^ 3)
  have q89 := (by positivity : (0 : ℝ) ≤ s)
  linarith only [ht0, ht1, hs0, hs1, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13,
    q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31,
    q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49,
    q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63, q64, q65, q66, q67,
    q68, q69, q70, q71, q72, q73, q74, q75, q76, q77, q78, q79, q80, q81, q82, q83, q84, q85,
    q86, q87, q88, q89]

end SmoothedOctagon
