/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.OuterFace.Residue
import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.OuterFace.LargeShape.TestOne.OffsetPowers

/-! # Test F₁ at the upper outer-face slope -/

@[expose] public section

namespace SmoothedOctagon

open Set Real

theorem lro_A_M1_hm_num {z : ℝ} (hz0 : 0 ≤ z) (_hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < 338 / 2296875 * z ^ 9 + 754247 / 4593750 * z ^ 8 + 1273876553 / 73500000
      * z ^ 7 + 297021080399 / 1911000000 * z ^ 6 + 3932671317853 / 6879600000 * z ^ 5
      + 109298365153 / 101920000 * z ^ 4 + 240551762039 / 220147200 * z ^ 3 + 3529377247
      / 5870592 * z ^ 2 + 5579457635 / 35223552 * z + 144572699 / 23482368 := by
  positivity


theorem lro_A_M1_hm_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    (-7 / 216 : ℝ) - (2 * lrb2 x (10 / 13) ((8 * x + 1303) / 1750) + 6 * lrb3 x (10 / 13) ((8
      * x + 1303) / 1750) / x) = (338 / 2296875 * (x - (3 / 2 : ℝ)) ^ 9 + 754247 / 4593750
      * (x - (3 / 2 : ℝ)) ^ 8 + 1273876553 / 73500000 * (x - (3 / 2 : ℝ)) ^ 7 + 297021080399
      / 1911000000 * (x - (3 / 2 : ℝ)) ^ 6 + 3932671317853 / 6879600000 * (x - (3 / 2
      : ℝ)) ^ 5 + 109298365153 / 101920000 * (x - (3 / 2 : ℝ)) ^ 4 + 240551762039 / 220147200
      * (x - (3 / 2 : ℝ)) ^ 3 + 3529377247 / 5870592 * (x - (3 / 2 : ℝ)) ^ 2 + 5579457635
      / 35223552 * (x - (3 / 2 : ℝ)) + 144572699 / 23482368) / ((x) * (x + 1) ^ 2 * (13 * x
      - 10) ^ 2) := by
  simp only [lrb2, lrb3, lrg2, lrq2, lrq3, lrW3, lrW4, lrd1, lrd2, lrJ2, ssE0]
  have hd0 : x ≠ 0 := by nlinarith
  have hd1 : x * 1 + 0 ≠ 0 := by nlinarith
  have hd2 : 0 + x * 1 ≠ 0 := by nlinarith
  have hd3 : 0 + 1 * x ≠ 0 := by nlinarith
  have hd4 : x + 0 ≠ 0 := by nlinarith
  have hd5 : x + 1 ≠ 0 := by nlinarith
  have hd6 : x * 1 + 1 ≠ 0 := by nlinarith
  have hd7 : 1 + x * 1 ≠ 0 := by nlinarith
  have hd8 : 1 + 1 * x ≠ 0 := by nlinarith
  have hd9 : x + 1 ≠ 0 := by nlinarith
  have hd10 : 13 * x - 10 ≠ 0 := by nlinarith
  have hd11 : x * 13 - 10 ≠ 0 := by nlinarith
  have hd12 : -10 + x * 13 ≠ 0 := by nlinarith
  have hd13 : -10 + 13 * x ≠ 0 := by nlinarith
  have hd14 : x - 10 / 13 ≠ 0 := by nlinarith
  field_simp
  ring

theorem lro_A_M1_hm {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (2 * lrb2 x (10 / 13) ((8 * x + 1303) / 1750) + 6 * lrb3 x (10 / 13) ((8 * x + 1303)
      / 1750) / x) < (-7 / 216 : ℝ) := by
  have hid := lro_A_M1_hm_id h0 h1
  have hn := lro_A_M1_hm_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < x := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 13 * x - 10 := by nlinarith
  have hD : 0 < (x) * (x + 1) ^ 2 * (13 * x - 10) ^ 2
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 2))
  have : 0 < (-7 / 216 : ℝ) - (2 * lrb2 x (10 / 13) ((8 * x + 1303) / 1750) + 6 * lrb3 x (10
    / 13) ((8 * x + 1303) / 1750) / x) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_T65_hm_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -114117788941 / 57153600 * z ^ 10 - 49622341388087 / 127008000 * z ^ 9
      - 313810519628904779 / 30481920000 * z ^ 8 - 10487461314991231831 / 91445760000 * z ^ 7
      - 1003458401239919818093 / 1524096000000 * z ^ 6 - 16095754024516074646057
      / 7925299200000 * z ^ 5 - 1925403363740817731207 / 594397440000 * z ^ 4
      - 401834109997678475321 / 181149696000 * z ^ 3 + 127298693886710280013 / 1293926400000
      * z ^ 2 + 175819441748536699967 / 172523520000 * z + 56153842718805027217 / 138018816000 := by
  nlinarith only [hz0, hz1,
    lro_pow_succ_le_half hz0 hz1 1, lro_pow_succ_le_half hz0 hz1 2,
    lro_pow_succ_le_half hz0 hz1 3,
    lro_pow_succ_le_half hz0 hz1 4,
    lro_pow_succ_le_half hz0 hz1 5,
    lro_pow_succ_le_half hz0 hz1 6,
    lro_pow_succ_le_half hz0 hz1 7,
    lro_pow_succ_le_half hz0 hz1 8,
    lro_pow_succ_le_half hz0 hz1 9]

theorem lro_A_T65_hm_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (6 / 5) (x + 10 / 13 * (6 / 5 - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ)
      = (-114117788941 / 57153600 * (x - (3 / 2 : ℝ)) ^ 10 - 49622341388087 / 127008000 * (x
      - (3 / 2 : ℝ)) ^ 9 - 313810519628904779 / 30481920000 * (x - (3 / 2 : ℝ)) ^ 8
      - 10487461314991231831 / 91445760000 * (x - (3 / 2 : ℝ)) ^ 7 - 1003458401239919818093
      / 1524096000000 * (x - (3 / 2 : ℝ)) ^ 6 - 16095754024516074646057 / 7925299200000 * (x
      - (3 / 2 : ℝ)) ^ 5 - 1925403363740817731207 / 594397440000 * (x - (3 / 2 : ℝ)) ^ 4
      - 401834109997678475321 / 181149696000 * (x - (3 / 2 : ℝ)) ^ 3 + 127298693886710280013
      / 1293926400000 * (x - (3 / 2 : ℝ)) ^ 2 + 175819441748536699967 / 172523520000 * (x
      - (3 / 2 : ℝ)) + 56153842718805027217 / 138018816000) /
      ((65 * x + 88) * (x + 1) ^ 2 * (65 * x + 361) ^ 3) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (6 / 5) + (x + 10 / 13 * (6 / 5 - 1)) = (65 * x + 88) / (65 : ℝ) by ring,
    show 2 * ((65 * x + 88) / (65 : ℝ)) + 7 * (6 / 5) = (65 * x + 361) / (65 / 2 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 65 * x + 88 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 65 * x + 361 ≠ 0 := by nlinarith
  have hp0 : 65 * x + 88 ≠ 0 := by nlinarith
  have hq0 : 65 * x + 361 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 65 * x + 88 = p at hp0 ⊢
  generalize hq : 65 * x + 361 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_T65_hm {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (6 / 5) (x + 10 / 13 * (6 / 5 - 1)) ((8 * x + 1303) / 1750) := by
  have hid := lro_A_T65_hm_id h0 h1
  have hn := lro_A_T65_hm_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 65 * x + 88 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 65 * x + 361 := by nlinarith
  have hD : 0 < (65 * x + 88) * (x + 1) ^ 2 * (65 * x + 361) ^ 3
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3))
  have : 0 < lroF1 x (6 / 5) (x + 10 / 13 * (6 / 5 - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_Tx_hm_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -77953446 / 765625 * z ^ 14 + 13625619391 / 1531250 * z ^ 13 - 489860387187
      / 4900000 * z ^ 12 - 299751308069943 / 79625000 * z ^ 11 - 90250240418491483
      / 2548000000 * z ^ 10 - 265833719162204383 / 1528800000 * z ^ 9 - 47865601022419085897
      / 91728000000 * z ^ 8 - 1926846354429514081 / 1911000000 * z ^ 7 - 17523309071646605083
      / 14112000000 * z ^ 6 - 10580614732015813543 / 12230400000 * z ^ 5
      - 4393002561345440981 / 36691200000 * z ^ 4 + 547527865416808439 / 1528800000 * z ^ 3
      + 132610694555110878047 / 391372800000 * z ^ 2 + 3490875328853472019 / 26091520000 * z
      + 435450820715300059 / 20873216000 := by
  nlinarith only [hz0, hz1, pow_nonneg hz0 2,
    lro_pow_succ_le_half hz0 hz1 2,
    lro_pow_succ_le_half hz0 hz1 3,
    lro_pow_succ_le_half hz0 hz1 4,
    lro_pow_succ_le_half hz0 hz1 5,
    lro_pow_succ_le_half hz0 hz1 6,
    lro_pow_succ_le_half hz0 hz1 7,
    lro_pow_succ_le_half hz0 hz1 8,
    lro_pow_succ_le_half hz0 hz1 9,
    lro_pow_succ_le_half hz0 hz1 10,
    lro_pow_succ_le_half hz0 hz1 11,
    pow_nonneg hz0 13]

theorem lro_A_Tx_hm_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (x) (x + 10 / 13 * (x - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ) = (-77953446
      / 765625 * (x - (3 / 2 : ℝ)) ^ 14 + 13625619391 / 1531250 * (x - (3 / 2 : ℝ)) ^ 13
      - 489860387187 / 4900000 * (x - (3 / 2 : ℝ)) ^ 12 - 299751308069943 / 79625000 * (x
      - (3 / 2 : ℝ)) ^ 11 - 90250240418491483 / 2548000000 * (x - (3 / 2 : ℝ)) ^ 10
      - 265833719162204383 / 1528800000 * (x - (3 / 2 : ℝ)) ^ 9 - 47865601022419085897
      / 91728000000 * (x - (3 / 2 : ℝ)) ^ 8 - 1926846354429514081 / 1911000000 * (x - (3 / 2
      : ℝ)) ^ 7 - 17523309071646605083 / 14112000000 * (x - (3 / 2 : ℝ)) ^ 6
      - 10580614732015813543 / 12230400000 * (x - (3 / 2 : ℝ)) ^ 5 - 4393002561345440981
      / 36691200000 * (x - (3 / 2 : ℝ)) ^ 4 + 547527865416808439 / 1528800000 * (x - (3 / 2
      : ℝ)) ^ 3 + 132610694555110878047 / 391372800000 * (x - (3 / 2 : ℝ)) ^ 2
      + 3490875328853472019 / 26091520000 * (x - (3 / 2 : ℝ)) + 435450820715300059 / 20873216000) /
      ((18 * x - 5) * (x + 1) ^ 2 * (163 * x - 20) ^ 3 * (x) ^ 4) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (x) + (x + 10 / 13 * (x - 1)) = (18 * x - 5) / (13 / 2 : ℝ) by ring,
    show 2 * ((18 * x - 5) / (13 / 2 : ℝ)) + 7 * (x) = (163 * x - 20) / (13 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 18 * x - 5 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 163 * x - 20 ≠ 0 := by nlinarith
  have hd3 : x ≠ 0 := by nlinarith
  have hp0 : 18 * x - 5 ≠ 0 := by nlinarith
  have hq0 : 163 * x - 20 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 18 * x - 5 = p at hp0 ⊢
  generalize hq : 163 * x - 20 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_Tx_hm {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (x) (x + 10 / 13 * (x - 1)) ((8 * x + 1303) / 1750) := by
  have hid := lro_A_Tx_hm_id h0 h1
  have hn := lro_A_Tx_hm_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 18 * x - 5 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 163 * x - 20 := by nlinarith
  have hP3 : 0 < x := by nlinarith
  have hD : 0 < (18 * x - 5) * (x + 1) ^ 2 * (163 * x - 20) ^ 3 * (x) ^ 4
    := (mul_pos (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3)) (pow_pos hP3 4))
  have : 0 < lroF1 x (x) (x + 10 / 13 * (x - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_M1_hp_num {z : ℝ} (hz0 : 0 ≤ z) (_hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < 169 / 240000 * z ^ 9 + 524719 / 1440000 * z ^ 8 + 33553553 / 1728000 * z ^ 7
      + 36993056221 / 224640000 * z ^ 6 + 267048799879 / 449280000 * z ^ 5 + 994323324571
      / 898560000 * z ^ 4 + 404304108239 / 359424000 * z ^ 3 + 89045594983 / 143769600
      * z ^ 2 + 98077933 / 599040 * z + 360231 / 53248 := by
  positivity


theorem lro_A_M1_hp_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    (-7 / 216 : ℝ) - (2 * lrb2 x (10 / 13) ((6 * x + 443) / 600) + 6 * lrb3 x (10 / 13) ((6
      * x + 443) / 600) / x) = (169 / 240000 * (x - (3 / 2 : ℝ)) ^ 9 + 524719 / 1440000 * (x
      - (3 / 2 : ℝ)) ^ 8 + 33553553 / 1728000 * (x - (3 / 2 : ℝ)) ^ 7 + 36993056221
      / 224640000 * (x - (3 / 2 : ℝ)) ^ 6 + 267048799879 / 449280000 * (x - (3 / 2 : ℝ)) ^ 5
      + 994323324571 / 898560000 * (x - (3 / 2 : ℝ)) ^ 4 + 404304108239 / 359424000 * (x - (3
      / 2 : ℝ)) ^ 3 + 89045594983 / 143769600 * (x - (3 / 2 : ℝ)) ^ 2 + 98077933 / 599040
      * (x - (3 / 2 : ℝ)) + 360231 / 53248) / ((x) * (x + 1) ^ 2 * (13 * x - 10) ^ 2) := by
  simp only [lrb2, lrb3, lrg2, lrq2, lrq3, lrW3, lrW4, lrd1, lrd2, lrJ2, ssE0]
  have hd0 : x ≠ 0 := by nlinarith
  have hd1 : x * 1 + 0 ≠ 0 := by nlinarith
  have hd2 : 0 + x * 1 ≠ 0 := by nlinarith
  have hd3 : 0 + 1 * x ≠ 0 := by nlinarith
  have hd4 : x + 0 ≠ 0 := by nlinarith
  have hd5 : x + 1 ≠ 0 := by nlinarith
  have hd6 : x * 1 + 1 ≠ 0 := by nlinarith
  have hd7 : 1 + x * 1 ≠ 0 := by nlinarith
  have hd8 : 1 + 1 * x ≠ 0 := by nlinarith
  have hd9 : x + 1 ≠ 0 := by nlinarith
  have hd10 : 13 * x - 10 ≠ 0 := by nlinarith
  have hd11 : x * 13 - 10 ≠ 0 := by nlinarith
  have hd12 : -10 + x * 13 ≠ 0 := by nlinarith
  have hd13 : -10 + 13 * x ≠ 0 := by nlinarith
  have hd14 : x - 10 / 13 ≠ 0 := by nlinarith
  field_simp
  ring

theorem lro_A_M1_hp {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (2 * lrb2 x (10 / 13) ((6 * x + 443) / 600) + 6 * lrb3 x (10 / 13) ((6 * x + 443) / 600)
      / x) < (-7 / 216 : ℝ) := by
  have hid := lro_A_M1_hp_id h0 h1
  have hn := lro_A_M1_hp_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < x := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 13 * x - 10 := by nlinarith
  have hD : 0 < (x) * (x + 1) ^ 2 * (13 * x - 10) ^ 2
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 2))
  have : 0 < (-7 / 216 : ℝ) - (2 * lrb2 x (10 / 13) ((6 * x + 443) / 600) + 6 * lrb3 x (10
    / 13) ((6 * x + 443) / 600) / x) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_T65_hp_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -53068651441 / 11943936 * z ^ 10 - 84925105420441 / 179159040 * z ^ 9
      - 61791373145040539 / 5374771200 * z ^ 8 - 445344564724725757 / 3583180800 * z ^ 7
      - 94741796697175154149 / 134369280000 * z ^ 6 - 10121754532060615217983 / 4658135040000
      * z ^ 5 - 32631167878795599204491 / 9316270080000 * z ^ 4 - 712410686364273802267
      / 286654464000 * z ^ 3 + 2647827800239383555857 / 1117952409600000 * z ^ 2
      + 2184605242806459945479 / 2070282240000 * z + 4730421513697269456577 / 11179524096000 := by
  nlinarith only [hz0, hz1,
    lro_pow_succ_le_half hz0 hz1 1, lro_pow_succ_le_half hz0 hz1 2,
    lro_pow_succ_le_half hz0 hz1 3,
    lro_pow_succ_le_half hz0 hz1 4,
    lro_pow_succ_le_half hz0 hz1 5,
    lro_pow_succ_le_half hz0 hz1 6,
    lro_pow_succ_le_half hz0 hz1 7,
    lro_pow_succ_le_half hz0 hz1 8,
    lro_pow_succ_le_half hz0 hz1 9]

theorem lro_A_T65_hp_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (6 / 5) (x + 10 / 13 * (6 / 5 - 1)) ((6 * x + 443) / 600) - (0 : ℝ)
      = (-53068651441 / 11943936 * (x - (3 / 2 : ℝ)) ^ 10 - 84925105420441 / 179159040 * (x
      - (3 / 2 : ℝ)) ^ 9 - 61791373145040539 / 5374771200 * (x - (3 / 2 : ℝ)) ^ 8
      - 445344564724725757 / 3583180800 * (x - (3 / 2 : ℝ)) ^ 7 - 94741796697175154149
      / 134369280000 * (x - (3 / 2 : ℝ)) ^ 6 - 10121754532060615217983 / 4658135040000 * (x
      - (3 / 2 : ℝ)) ^ 5 - 32631167878795599204491 / 9316270080000 * (x - (3 / 2 : ℝ)) ^ 4
      - 712410686364273802267 / 286654464000 * (x - (3 / 2 : ℝ)) ^ 3 + 2647827800239383555857
      / 1117952409600000 * (x - (3 / 2 : ℝ)) ^ 2 + 2184605242806459945479 / 2070282240000
      * (x - (3 / 2 : ℝ)) + 4730421513697269456577 / 11179524096000) /
      ((65 * x + 88) * (x + 1) ^ 2 * (65 * x + 361) ^ 3) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (6 / 5) + (x + 10 / 13 * (6 / 5 - 1)) = (65 * x + 88) / (65 : ℝ) by ring,
    show 2 * ((65 * x + 88) / (65 : ℝ)) + 7 * (6 / 5) = (65 * x + 361) / (65 / 2 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 65 * x + 88 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 65 * x + 361 ≠ 0 := by nlinarith
  have hp0 : 65 * x + 88 ≠ 0 := by nlinarith
  have hq0 : 65 * x + 361 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 65 * x + 88 = p at hp0 ⊢
  generalize hq : 65 * x + 361 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_T65_hp {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (6 / 5) (x + 10 / 13 * (6 / 5 - 1)) ((6 * x + 443) / 600) := by
  have hid := lro_A_T65_hp_id h0 h1
  have hn := lro_A_T65_hp_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 65 * x + 88 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 65 * x + 361 := by nlinarith
  have hD : 0 < (65 * x + 88) * (x + 1) ^ 2 * (65 * x + 361) ^ 3
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3))
  have : 0 < lroF1 x (6 / 5) (x + 10 / 13 * (6 / 5 - 1)) ((6 * x + 443) / 600) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_Tx_hp_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -38976723 / 80000 * z ^ 14 + 2181075779 / 160000 * z ^ 13 + 81101126123
      / 960000 * z ^ 12 - 26784842750183 / 14976000 * z ^ 11 - 4431913819102987 / 187200000
      * z ^ 10 - 288018903840508513 / 2246400000 * z ^ 9 - 66046266077838117 / 166400000
      * z ^ 8 - 20456503209576554977 / 26956800000 * z ^ 7 - 18794062135557331667
      / 21565440000 * z ^ 6 - 32725428830714160847 / 71884800000 * z ^ 5
      + 92646529959433815721 / 431308800000 * z ^ 4 + 477402576181668438953 / 862617600000
      * z ^ 3 + 119494192017223040333 / 287539200000 * z ^ 2 + 3272811932357876443
      / 21565440000 * z + 783638192308267771 / 34504704000 := by
  nlinarith only [hz0, hz1, pow_nonneg hz0 2,
    pow_nonneg hz0 3,
    lro_pow_succ_le_half hz0 hz1 3,
    lro_pow_succ_le_half hz0 hz1 4,
    lro_pow_succ_le_half hz0 hz1 5,
    lro_pow_succ_le_half hz0 hz1 6,
    lro_pow_succ_le_half hz0 hz1 7,
    lro_pow_succ_le_half hz0 hz1 8,
    lro_pow_succ_le_half hz0 hz1 9,
    lro_pow_succ_le_half hz0 hz1 10,
    pow_nonneg hz0 12,
    pow_nonneg hz0 13,
    lro_pow_succ_le_half hz0 hz1 13]

theorem lro_A_Tx_hp_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (x) (x + 10 / 13 * (x - 1)) ((6 * x + 443) / 600) - (0 : ℝ) = (-38976723 / 80000
      * (x - (3 / 2 : ℝ)) ^ 14 + 2181075779 / 160000 * (x - (3 / 2 : ℝ)) ^ 13 + 81101126123
      / 960000 * (x - (3 / 2 : ℝ)) ^ 12 - 26784842750183 / 14976000 * (x - (3 / 2 : ℝ)) ^ 11
      - 4431913819102987 / 187200000 * (x - (3 / 2 : ℝ)) ^ 10 - 288018903840508513
      / 2246400000 * (x - (3 / 2 : ℝ)) ^ 9 - 66046266077838117 / 166400000 * (x - (3 / 2
      : ℝ)) ^ 8 - 20456503209576554977 / 26956800000 * (x - (3 / 2 : ℝ)) ^ 7
      - 18794062135557331667 / 21565440000 * (x - (3 / 2 : ℝ)) ^ 6 - 32725428830714160847
      / 71884800000 * (x - (3 / 2 : ℝ)) ^ 5 + 92646529959433815721 / 431308800000 * (x - (3
      / 2 : ℝ)) ^ 4 + 477402576181668438953 / 862617600000 * (x - (3 / 2 : ℝ)) ^ 3
      + 119494192017223040333 / 287539200000 * (x - (3 / 2 : ℝ)) ^ 2 + 3272811932357876443
      / 21565440000 * (x - (3 / 2 : ℝ)) + 783638192308267771 / 34504704000) /
      ((18 * x - 5) * (x + 1) ^ 2 * (163 * x - 20) ^ 3 * (x) ^ 4) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (x) + (x + 10 / 13 * (x - 1)) = (18 * x - 5) / (13 / 2 : ℝ) by ring,
    show 2 * ((18 * x - 5) / (13 / 2 : ℝ)) + 7 * (x) = (163 * x - 20) / (13 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 18 * x - 5 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 163 * x - 20 ≠ 0 := by nlinarith
  have hd3 : x ≠ 0 := by nlinarith
  have hp0 : 18 * x - 5 ≠ 0 := by nlinarith
  have hq0 : 163 * x - 20 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 18 * x - 5 = p at hp0 ⊢
  generalize hq : 163 * x - 20 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_Tx_hp {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (x) (x + 10 / 13 * (x - 1)) ((6 * x + 443) / 600) := by
  have hid := lro_A_Tx_hp_id h0 h1
  have hn := lro_A_Tx_hp_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 18 * x - 5 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 163 * x - 20 := by nlinarith
  have hP3 : 0 < x := by nlinarith
  have hD : 0 < (18 * x - 5) * (x + 1) ^ 2 * (163 * x - 20) ^ 3 * (x) ^ 4
    := (mul_pos (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3)) (pow_pos hP3 4))
  have : 0 < lroF1 x (x) (x + 10 / 13 * (x - 1)) ((6 * x + 443) / 600) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith

end SmoothedOctagon
