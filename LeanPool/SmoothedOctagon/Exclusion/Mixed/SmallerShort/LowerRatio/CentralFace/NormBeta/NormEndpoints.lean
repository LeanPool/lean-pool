/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.NormBeta.PolynomialData

/-!
# Lower-ratio central-face norm bounds at both beta endpoints

The two certificates bound the norm derivative at `u = 19/25`. Both use the same denominator.
-/

@[expose] public section

namespace SmoothedOctagon

open Set Real

/-- Clear the common denominator of the norm term before inserting a beta endpoint. -/
private theorem norm_derivative_scaled {x u : ℝ} (hx : 0 < x) :
    lrcGu x u * (x * (x + 2)) ^ 2 =
      (1 + x) ^ 2 * (2 * (1 - u) * (1 + x) ^ 4 - 2 * (1 + x) ^ 2 - 2 * (1 + x) + 4) / 16 := by
  have sum_ne : 1 + x ≠ 0 := by positivity
  have product_ne : x * (x + 2) ≠ 0 := by positivity
  unfold lrcGu lrcv lrcE
  generalize 1 + x = S at sum_ne ⊢
  generalize x * (x + 2) = Q at product_ne ⊢
  field_simp
  ring

/-- Clear the beta term while keeping the paired norm and its denominator factored. -/
private theorem beta_norm_derivative_scaled {x a b : ℝ} (ha : a ≠ 0) (hk : lrcK x a ≠ 0) :
    lrcR2u x a b * (a * lrcK x a ^ 2) =
      2 * a * ssDg x b a * (ssDg x b a - (1 + x) ^ 3) + (a + b) * lrcK x a ^ 2 -
        a * lrcK x a * (2 * ssDg x b a - (1 + x) ^ 3) := by
  unfold lrcR2u lrcwu lrcd lrcL
  generalize 1 + x = S
  generalize ssDg x b a = D
  generalize lrcK x a = K at hk ⊢
  field_simp

/-- Factored numerator for the norm derivative bound before fixing the beta endpoint. -/
private noncomputable def normEndpointNumerator (x a b : ℝ) : ℝ :=
  a * lrcK x a ^ 2 *
      ((1 + x) ^ 2 * (2 * (1 - 19 / 25) * (1 + x) ^ 4 - 2 * (1 + x) ^ 2 -
        2 * (1 + x) + 4) / 16) -
    7 / 96 * (x * (x + 2)) ^ 2 *
      (2 * a * ssDg x b a * (ssDg x b a - (1 + x) ^ 3) + (a + b) * lrcK x a ^ 2 -
        a * lrcK x a * (2 * ssDg x b a - (1 + x) ^ 3)) +
    1 / 5 * (a * x ^ 2 * (x + 2) ^ 2 * lrcK x a ^ 2)

private theorem norm_endpoint_cleared {x a b : ℝ} (hx : 0 < x) (ha : a ≠ 0) :
    (lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a b + 1 / 5) *
        (a * x ^ 2 * (x + 2) ^ 2 * lrcK x a ^ 2) = normEndpointNumerator x a b := by
  have hk : lrcK x a ≠ 0 := by unfold lrcK; positivity
  calc
    _ = a * lrcK x a ^ 2 * (lrcGu x (19 / 25) * (x * (x + 2)) ^ 2) -
          7 / 96 * (x * (x + 2)) ^ 2 * (lrcR2u x a b * (a * lrcK x a ^ 2)) +
          1 / 5 * (a * x ^ 2 * (x + 2) ^ 2 * lrcK x a ^ 2) := by ring
    _ = _ := by
      unfold normEndpointNumerator
      rw [norm_derivative_scaled hx, beta_norm_derivative_scaled ha hk]

theorem lrcPu0s_pos {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s) (hs1 : s
  ≤ (31 / 200 : ℝ)) :
    (0 : ℝ) ≤ lrcPu0s t s := by
  unfold lrcPu0s
  have q0 := hs1
  have q1 := (by positivity : (0 : ℝ) ≤ s ^ 2)
  have q2 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 2)
  have q3 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 3)
  have q4 := (by positivity : (0 : ℝ) ≤ s ^ 5)
  have q5 := (by positivity : (0 : ℝ) ≤ t)
  have q6 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t)
  have q7 := (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q8 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q9 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 3)
  have q10 := (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q11 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q12 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q13 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q14 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 3)
  have q15 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t * s ^ 5)
  have q16 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 4)
  have q17 := (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q18 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q19 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q20 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q21 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 4)
  have q22 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 4)
  have q23 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q24 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q25 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 2)
  have q26 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 2)
  have q27 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q28 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q29 := (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q30 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q31 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 2)
  have q32 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 2)
  have q33 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 4)
  have q34 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 4)
  have q35 := (by positivity : (0 : ℝ) ≤ t ^ 6)
  have q36 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6)
  have q37 := (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 2)
  have q38 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 2)
  have q39 := (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 4)
  have q40 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 4)
  have q41 := (by positivity : (0 : ℝ) ≤ t ^ 7)
  have q42 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7)
  have q43 := (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 2)
  have q44 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 2)
  have q45 := (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 4)
  have q46 := (by positivity : (0 : ℝ) ≤ t ^ 8)
  have q47 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8)
  have q48 := (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 2)
  have q49 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 2)
  have q50 := (by positivity : (0 : ℝ) ≤ t ^ 9)
  have q51 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 9)
  have q52 := (by positivity : (0 : ℝ) ≤ t ^ 9 * s ^ 2)
  have q53 := (by positivity : (0 : ℝ) ≤ t ^ 10)
  have q54 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 10)
  have q55 := (by positivity : (0 : ℝ) ≤ t ^ 11)
  linarith only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36,
    q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55]

theorem lrcPu0x_eq (x a : ℝ) : lrcPu0x x a = lrcPu0s (x - 41 / 25) ((1013 * x + 676) / 2340
  - a) := by
  unfold lrcPu0x lrcPu0s
  ring

theorem lrcPu0_id {x a : ℝ} (hx : 41 / 25 ≤ x) (ha : 1 ≤ a) :
    lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a (x + (a - 1) / 2) + 1 / 5 = lrcPu0x x a / ((a)
      * (x) ^ 2 * (x + 2) ^ 2 * (x * (x + 2) + a ^ 2) ^ 2) := by
  have hx0 : 0 < x := by linarith only [hx]
  have ha0 : 0 < a := by linarith only [ha]
  have denominator_ne : a * x ^ 2 * (x + 2) ^ 2 * lrcK x a ^ 2 ≠ 0 := by
    unfold lrcK
    positivity
  apply (eq_div_iff denominator_ne).2
  rw [norm_endpoint_cleared hx0 ha0.ne']
  simp only [normEndpointNumerator, ssDg, lrcK, lrcPu0x]
  ring

theorem lrcPu1s_pos {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s) (hs1 : s
  ≤ (31 / 200 : ℝ)) :
    (0 : ℝ) ≤ lrcPu1s t s := by
  unfold lrcPu1s
  have q0 := hs1
  have q1 := (by positivity : (0 : ℝ) ≤ s ^ 2)
  have q2 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 2)
  have q3 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 3)
  have q4 := (by positivity : (0 : ℝ) ≤ s ^ 5)
  have q5 := (by positivity : (0 : ℝ) ≤ t)
  have q6 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t)
  have q7 := (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q8 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q9 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 3)
  have q10 := (by positivity : (0 : ℝ) ≤ t * s ^ 5)
  have q11 := (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q12 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q13 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q14 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q15 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 3)
  have q16 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 5)
  have q17 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q18 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q19 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q20 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q21 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 4)
  have q22 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 5)
  have q23 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q24 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q25 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 2)
  have q26 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 2)
  have q27 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q28 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 4)
  have q29 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q30 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q31 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 2)
  have q32 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 2)
  have q33 := (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 4)
  have q34 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5 * s ^ 4)
  have q35 := (by positivity : (0 : ℝ) ≤ t ^ 6)
  have q36 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6)
  have q37 := (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 2)
  have q38 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 2)
  have q39 := (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 4)
  have q40 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 6 * s ^ 4)
  have q41 := (by positivity : (0 : ℝ) ≤ t ^ 7)
  have q42 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7)
  have q43 := (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 2)
  have q44 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 2)
  have q45 := (by positivity : (0 : ℝ) ≤ t ^ 7 * s ^ 4)
  have q46 := (by positivity : (0 : ℝ) ≤ t ^ 8)
  have q47 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8)
  have q48 := (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 2)
  have q49 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 8 * s ^ 2)
  have q50 := (by positivity : (0 : ℝ) ≤ t ^ 9)
  have q51 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 9)
  have q52 := (by positivity : (0 : ℝ) ≤ t ^ 9 * s ^ 2)
  have q53 := (by positivity : (0 : ℝ) ≤ t ^ 10)
  have q54 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 10)
  have q55 := (by positivity : (0 : ℝ) ≤ t ^ 11)
  linarith only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17,
    q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36,
    q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55]

theorem lrcPu1x_eq (x a : ℝ) : lrcPu1x x a = lrcPu1s (x - 41 / 25) ((1013 * x + 676) / 2340
  - a) := by
  unfold lrcPu1x lrcPu1s
  ring

theorem lrcPu1_id {x a : ℝ} (hx : 41 / 25 ≤ x) (ha : 1 ≤ a) :
    lrcGu x (19 / 25) - 7 / 96 * lrcR2u x a (x + 10 / 13 * (a - 1)) + 1 / 5 = lrcPu1x x a
      / ((a) * (x) ^ 2 * (x + 2) ^ 2 * (x * (x + 2) + a ^ 2) ^ 2) := by
  have hx0 : 0 < x := by linarith only [hx]
  have ha0 : 0 < a := by linarith only [ha]
  have denominator_ne : a * x ^ 2 * (x + 2) ^ 2 * lrcK x a ^ 2 ≠ 0 := by
    unfold lrcK
    positivity
  apply (eq_div_iff denominator_ne).2
  rw [norm_endpoint_cleared hx0 ha0.ne']
  simp only [normEndpointNumerator, ssDg, lrcK, lrcPu1x]
  ring

end SmoothedOctagon
