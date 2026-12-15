/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.Shape1
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.Shape2.CurvatureSign
import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.CentralFace.Shape2.CurvatureTranslation

/-!
# Smaller-short window, lower ratio, central face: the curvature signs of the second test

Below the tangent chord `α_U` of the cap, `0 ≤ y'' ≤ 1/2` for
`y = 2α(α + β₊)/K`, and the curvature circuit `(N''V - NV'')V - 2V′(N′V - NV′) + V³(log y)''` is at
least `V³/700`. Each sign is a two-variable polynomial bounded termwise in
`x = 41/25 + t`, `α = α_U(x) - s`.

## Main API

* `lrcPy2s_pos`, `lrcPy3s_pos`, `lrcPcs_pos` with their unshifted forms and bridges.
-/

@[expose] public section

namespace SmoothedOctagon

/-- Numerator of `y''` along `β₊` (`y = 2αB/K`). -/
noncomputable def lrcPy2x (x a : ℝ) : ℝ :=
  92 / 13 * x ^ 4 - 12 * x ^ 3 * a + 368 / 13 * x ^ 3 - 276 / 13 * x ^ 2 * a ^ 2 - 192 / 13
    * x ^ 2 * a + 368 / 13 * x ^ 2 + 4 * x * a ^ 3 - 552 / 13 * x * a ^ 2 + 240 / 13 * x * a
    - 40 / 13 * a ^ 3

/-- Its shift to the domain variables. -/
noncomputable def lrcPy2s (t s : ℝ) : ℝ :=
  -5676874183 / 3203226000 * t ^ 4 + 75959 / 2700 * t ^ 3 * s - 3147304525253 / 520524225000
    * t ^ 3 - 3127 / 195 * t ^ 2 * s ^ 2 + 9933076193 / 49432500 * t ^ 2 * s + 39962689859113
    / 2168850937500 * t ^ 2 - 4 * t * s ^ 3 - 6057932 / 63375 * t * s ^ 2 + 543102975263
    / 1235812500 * t * s + 25865942291554357 / 325327640625000 * t - 1132 / 325 * s ^ 3
    - 184265881 / 1584375 * s ^ 2 + 28282234231133 / 92685937500 * s + 1088381801136473231
    / 16266382031250000

theorem lrcPy2s_pos {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (9 / 25 : ℝ)) (hs0 : 0 ≤ s) (hs1 : s
  ≤ (31 / 200 : ℝ)) :
    (0 : ℝ) ≤ lrcPy2s t s := by
  unfold lrcPy2s
  nlinarith [mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 3),
    mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t * s ^ 2),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 2),
    mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ t ^ 2),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 2),
    mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s),
    (by positivity : (0 : ℝ) ≤ t ^ 3 * s),
    (by positivity : (0 : ℝ) ≤ t ^ 2 * s),
    (by positivity : (0 : ℝ) ≤ t ^ 2),
    (by positivity : (0 : ℝ) ≤ t * s),
    (by positivity : (0 : ℝ) ≤ t),
    (by positivity : (0 : ℝ) ≤ s)]

theorem lrcPy2x_eq (x a : ℝ) : lrcPy2x x a = lrcPy2s (x - 41 / 25) ((1013 * x + 676) / 2340
  - a) := by
  unfold lrcPy2x lrcPy2s
  ring

/-- Numerator of `1/2 - y''`. -/
noncomputable def lrcPy3x (x a : ℝ) : ℝ :=
  1 / 2 * x ^ 6 + 3 * x ^ 5 + 3 / 2 * x ^ 4 * a ^ 2 - 14 / 13 * x ^ 4 + 6 * x ^ 3 * a ^ 2
    + 12 * x ^ 3 * a - 316 / 13 * x ^ 3 + 3 / 2 * x ^ 2 * a ^ 4 + 354 / 13 * x ^ 2 * a ^ 2
    + 192 / 13 * x ^ 2 * a - 368 / 13 * x ^ 2 + 3 * x * a ^ 4 - 4 * x * a ^ 3 + 552 / 13 * x
    * a ^ 2 - 240 / 13 * x * a + 1 / 2 * a ^ 6 + 40 / 13 * a ^ 3

/-- Its shift to the domain variables. -/
noncomputable def lrcPy3s (t s : ℝ) : ℝ :=
  274849281778075339609 / 328341017826432000000 * t ^ 6 - 42822549131042693
    / 23386112380800000 * t ^ 5 * s + 17779272620923937725669 / 1368087574276800000000
    * t ^ 5 + 13792131060241 / 3997626048000 * t ^ 4 * s ^ 2 - 2710089538466287313
    / 116930561904000000 * t ^ 4 * s + 1145911481656479426832129 / 13680875742768000000000
    * t ^ 4 - 4367578877 / 1281290400 * t ^ 3 * s ^ 3 + 873483797937181 / 24985162800000
    * t ^ 3 * s ^ 2 - 208118860574853562733 / 1461632023800000000 * t ^ 3 * s
    + 70430681553864840403994989 / 256516420176900000000000 * t ^ 3 + 2121289 / 730080
    * t ^ 2 * s ^ 4 - 270388346057 / 10677420000 * t ^ 2 * s ^ 3 + 60097947804273721
    / 416419380000000 * t ^ 2 * s ^ 2 - 17352276198804235740953 / 36540800595000000000
    * t ^ 2 * s + 3955924488917767650360790249 / 8550547339230000000000000 * t ^ 2 - 1013
    / 780 * t * s ^ 5 + 131470549 / 9126000 * t * s ^ 4 - 14976901614437 / 266935500000 * t
    * s ^ 3 + 4637318670088333861 / 15615726750000000 * t * s ^ 2 - 1386901724789502548173973
    / 1827040029750000000000 * t * s + 196624388306313954250540633909
    / 534409208701875000000000000 * t + 1 / 2 * s ^ 6 - 58433 / 19500 * s ^ 5 + 7500308209
    / 456300000 * s ^ 4 - 846035682192017 / 20020162500000 * s ^ 3 + 360450368506278141601
    / 1561572675000000000 * s ^ 2 - 102908937587640418601893793 / 228380003718750000000000
    * s + 8192385118466406325437004381969 / 80161381305281250000000000000

theorem lrcPy3s_pos {t s : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ (9 / 25 : ℝ)) (_hs0 : 0 ≤ s)
    (hs1 : s ≤ (31 / 200 : ℝ)) :
    (0 : ℝ) ≤ lrcPy3s t s := by
  unfold lrcPy3s
  have q0 := hs1
  have q1 := (by positivity : (0 : ℝ) ≤ s ^ 2)
  have q2 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 2)
  have q3 := (by positivity : (0 : ℝ) ≤ s ^ 4)
  have q4 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ s ^ 4)
  have q5 := (by positivity : (0 : ℝ) ≤ s ^ 6)
  have q6 := (by positivity : (0 : ℝ) ≤ t)
  have q7 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t)
  have q8 := (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q9 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 2)
  have q10 := (by positivity : (0 : ℝ) ≤ t * s ^ 4)
  have q11 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t * s ^ 4)
  have q12 := (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q13 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2)
  have q14 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q15 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 2)
  have q16 := (by positivity : (0 : ℝ) ≤ t ^ 2 * s ^ 4)
  have q17 := (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q18 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3)
  have q19 := (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q20 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 3 * s ^ 2)
  have q21 := (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q22 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 4)
  have q23 := (by positivity : (0 : ℝ) ≤ t ^ 4 * s ^ 2)
  have q24 := (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q25 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ t ^ 5)
  have q26 := (by positivity : (0 : ℝ) ≤ t ^ 6)
  ring_nf at *
  linarith

theorem lrcPy3x_eq (x a : ℝ) : lrcPy3x x a = lrcPy3s (x - 41 / 25) ((1013 * x + 676) / 2340
  - a) := by
  unfold lrcPy3x lrcPy3s
  ring

theorem lrcPcx_eq (x a : ℝ) : lrcPcx x a = lrcPcs (x - 41 / 25) ((1013 * x + 676) / 2340 - a) := by
  have shiftX : x - 41 / 25 + 41 / 25 = x := sub_add_cancel _ _
  simpa only [shiftX, sub_sub_cancel] using
    lrcPcx_translated (x - 41 / 25) ((1013 * x + 676) / 2340 - a)

end SmoothedOctagon
