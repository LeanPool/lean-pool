/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.OuterFace.Residue

/-! # Test F₁ at the lower outer-face slope -/

@[expose] public section

namespace SmoothedOctagon

open Set Real

/-- Bound successive powers of the nonnegative offset from `x = 3/2`. -/
theorem lro_pow_succ_le_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) (n : ℕ) :
    z ^ (n + 1) ≤ z ^ n * (1 / 2) := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left hz1 (pow_nonneg hz0 n)

theorem lro_A_M1_lm_num {z : ℝ} (hz0 : 0 ≤ z) (_hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < 3698 / 2296875 * z ^ 9 + 2524057 / 1531250 * z ^ 8 + 12094033489 / 73500000
      * z ^ 7 + 9768831887209 / 6321000000 * z ^ 6 + 137714554609843 / 22755600000 * z ^ 5
      + 111703413098381 / 9102240000 * z ^ 4 + 9927002879321 / 728179200 * z ^ 3
      + 156324902873 / 19418112 * z ^ 2 + 9251829975 / 4315136 * z + 926451621 / 8630272 := by
  positivity


theorem lro_A_M1_lm_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    (-7 / 216 : ℝ) - (2 * lrb2 x (24 / 43) ((8 * x + 1303) / 1750) + 6 * lrb3 x (24 / 43) ((8
      * x + 1303) / 1750) / x) = (3698 / 2296875 * (x - (3 / 2 : ℝ)) ^ 9 + 2524057 / 1531250
      * (x - (3 / 2 : ℝ)) ^ 8 + 12094033489 / 73500000 * (x - (3 / 2 : ℝ)) ^ 7
      + 9768831887209 / 6321000000 * (x - (3 / 2 : ℝ)) ^ 6 + 137714554609843 / 22755600000
      * (x - (3 / 2 : ℝ)) ^ 5 + 111703413098381 / 9102240000 * (x - (3 / 2 : ℝ)) ^ 4
      + 9927002879321 / 728179200 * (x - (3 / 2 : ℝ)) ^ 3 + 156324902873 / 19418112 * (x - (3
      / 2 : ℝ)) ^ 2 + 9251829975 / 4315136 * (x - (3 / 2 : ℝ)) + 926451621 / 8630272) / ((x)
      * (x + 1) ^ 2 * (43 * x - 24) ^ 2) := by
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
  have hd10 : 43 * x - 24 ≠ 0 := by nlinarith
  have hd11 : x * 43 - 24 ≠ 0 := by nlinarith
  have hd12 : -24 + x * 43 ≠ 0 := by nlinarith
  have hd13 : -24 + 43 * x ≠ 0 := by nlinarith
  have hd14 : x - 24 / 43 ≠ 0 := by nlinarith
  field_simp
  ring

theorem lro_A_M1_lm {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (2 * lrb2 x (24 / 43) ((8 * x + 1303) / 1750) + 6 * lrb3 x (24 / 43) ((8 * x + 1303)
      / 1750) / x) < (-7 / 216 : ℝ) := by
  have hid := lro_A_M1_lm_id h0 h1
  have hn := lro_A_M1_lm_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < x := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 43 * x - 24 := by nlinarith
  have hD : 0 < (x) * (x + 1) ^ 2 * (43 * x - 24) ^ 2
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 2))
  have : 0 < (-7 / 216 : ℝ) - (2 * lrb2 x (24 / 43) ((8 * x + 1303) / 1750) + 6 * lrb3 x (24
    / 43) ((8 * x + 1303) / 1750) / x) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_T65_lm_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -13660096318381 / 7144200000 * z ^ 10 - 53401416400383311 / 142884000000
      * z ^ 9 - 22362763716674720909 / 2286144000000 * z ^ 8 - 82375512629670010049
      / 762048000000 * z ^ 7 - 936457954122192686573 / 1524096000000 * z ^ 6
      - 1088687835613079980727 / 582543360000 * z ^ 5 - 12709490484189158591537
      / 4369075200000 * z ^ 4 - 21789835852045170343381 / 11650867200000 * z ^ 3
      + 202884918828559806329 / 863027200000 * z ^ 2 + 333196159308475870653 / 345210880000
      * z + 99171783211623395643 / 276168704000 := by
  nlinarith only [hz0, hz1, lro_pow_succ_le_half hz0 hz1 1, lro_pow_succ_le_half hz0 hz1 2,
    lro_pow_succ_le_half hz0 hz1 3,
    lro_pow_succ_le_half hz0 hz1 4,
    lro_pow_succ_le_half hz0 hz1 5,
    lro_pow_succ_le_half hz0 hz1 6,
    lro_pow_succ_le_half hz0 hz1 7,
    lro_pow_succ_le_half hz0 hz1 8,
    lro_pow_succ_le_half hz0 hz1 9]

theorem lro_A_T65_lm_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (6 / 5) (x + 24 / 43 * (6 / 5 - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ)
      = (-13660096318381 / 7144200000 * (x - (3 / 2 : ℝ)) ^ 10 - 53401416400383311
      / 142884000000 * (x - (3 / 2 : ℝ)) ^ 9 - 22362763716674720909 / 2286144000000 * (x - (3
      / 2 : ℝ)) ^ 8 - 82375512629670010049 / 762048000000 * (x - (3 / 2 : ℝ)) ^ 7
      - 936457954122192686573 / 1524096000000 * (x - (3 / 2 : ℝ)) ^ 6
      - 1088687835613079980727 / 582543360000 * (x - (3 / 2 : ℝ)) ^ 5
      - 12709490484189158591537 / 4369075200000 * (x - (3 / 2 : ℝ)) ^ 4
      - 21789835852045170343381 / 11650867200000 * (x - (3 / 2 : ℝ)) ^ 3
      + 202884918828559806329 / 863027200000 * (x - (3 / 2 : ℝ)) ^ 2 + 333196159308475870653
      / 345210880000 * (x - (3 / 2 : ℝ)) + 99171783211623395643 / 276168704000) /
      ((215 * x + 282) * (x + 1) ^ 2 * (43 * x + 237) ^ 3) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (6 / 5) + (x + 24 / 43 * (6 / 5 - 1)) = (215 * x + 282) / (215 : ℝ) by ring,
    show 2 * ((215 * x + 282) / (215 : ℝ)) + 7 * (6 / 5) = (43 * x + 237) / (43 / 2 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 215 * x + 282 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 43 * x + 237 ≠ 0 := by nlinarith
  have hp0 : 215 * x + 282 ≠ 0 := by nlinarith
  have hq0 : 43 * x + 237 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 215 * x + 282 = p at hp0 ⊢
  generalize hq : 43 * x + 237 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_T65_lm {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (6 / 5) (x + 24 / 43 * (6 / 5 - 1)) ((8 * x + 1303) / 1750) := by
  have hid := lro_A_T65_lm_id h0 h1
  have hn := lro_A_T65_lm_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 215 * x + 282 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 43 * x + 237 := by nlinarith
  have hD : 0 < (215 * x + 282) * (x + 1) ^ 2 * (43 * x + 237) ^ 3
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3))
  have : 0 < lroF1 x (6 / 5) (x + 24 / 43 * (6 / 5 - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_Tx_lm_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -1555628371 / 153125 * z ^ 14 + 2714402671093 / 3062500 * z ^ 13
      - 1436570973397949 / 147000000 * z ^ 12 - 2395728939954041507 / 6321000000 * z ^ 11
      - 55275614478328740661 / 15170400000 * z ^ 10 - 796167829403948363 / 43344000 * z ^ 9
      - 8664499224004405953937 / 151704000000 * z ^ 8 - 5875481989434836845501 / 50568000000
      * z ^ 7 - 10512322262322782329093 / 67424000000 * z ^ 6 - 885241578192732621797
      / 6742400000 * z ^ 5 - 5958093857846650118989 / 107878400000 * z ^ 4
      + 845290493920320587547 / 107878400000 * z ^ 3 + 1382490138144116087721 / 61644800000
      * z ^ 2 + 463947944393177373321 / 43151360000 * z + 15884750515717780929 / 8630272000 := by
  nlinarith only [hz0, hz1, lro_pow_succ_le_half hz0 hz1 1, lro_pow_succ_le_half hz0 hz1 2,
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

theorem lro_A_Tx_lm_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (x) (x + 24 / 43 * (x - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ) = (-1555628371
      / 153125 * (x - (3 / 2 : ℝ)) ^ 14 + 2714402671093 / 3062500 * (x - (3 / 2 : ℝ)) ^ 13
      - 1436570973397949 / 147000000 * (x - (3 / 2 : ℝ)) ^ 12 - 2395728939954041507
      / 6321000000 * (x - (3 / 2 : ℝ)) ^ 11 - 55275614478328740661 / 15170400000 * (x - (3
      / 2 : ℝ)) ^ 10 - 796167829403948363 / 43344000 * (x - (3 / 2 : ℝ)) ^ 9
      - 8664499224004405953937 / 151704000000 * (x - (3 / 2 : ℝ)) ^ 8
      - 5875481989434836845501 / 50568000000 * (x - (3 / 2 : ℝ)) ^ 7
      - 10512322262322782329093 / 67424000000 * (x - (3 / 2 : ℝ)) ^ 6 - 885241578192732621797
      / 6742400000 * (x - (3 / 2 : ℝ)) ^ 5 - 5958093857846650118989 / 107878400000 * (x - (3
      / 2 : ℝ)) ^ 4 + 845290493920320587547 / 107878400000 * (x - (3 / 2 : ℝ)) ^ 3
      + 1382490138144116087721 / 61644800000 * (x - (3 / 2 : ℝ)) ^ 2 + 463947944393177373321
      / 43151360000 * (x - (3 / 2 : ℝ)) + 15884750515717780929 / 8630272000) /
      ((55 * x - 12) * (x + 1) ^ 2 * (521 * x - 48) ^ 3 * (x) ^ 4) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (x) + (x + 24 / 43 * (x - 1)) = (55 * x - 12) / (43 / 2 : ℝ) by ring,
    show 2 * ((55 * x - 12) / (43 / 2 : ℝ)) + 7 * (x) = (521 * x - 48) / (43 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 55 * x - 12 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 521 * x - 48 ≠ 0 := by nlinarith
  have hd3 : x ≠ 0 := by nlinarith
  have hp0 : 55 * x - 12 ≠ 0 := by nlinarith
  have hq0 : 521 * x - 48 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 55 * x - 12 = p at hp0 ⊢
  generalize hq : 521 * x - 48 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_Tx_lm {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (x) (x + 24 / 43 * (x - 1)) ((8 * x + 1303) / 1750) := by
  have hid := lro_A_Tx_lm_id h0 h1
  have hn := lro_A_Tx_lm_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 55 * x - 12 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 521 * x - 48 := by nlinarith
  have hP3 : 0 < x := by nlinarith
  have hD : 0 < (55 * x - 12) * (x + 1) ^ 2 * (521 * x - 48) ^ 3 * (x) ^ 4
    := (mul_pos (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3)) (pow_pos hP3 4))
  have : 0 < lroF1 x (x) (x + 24 / 43 * (x - 1)) ((8 * x + 1303) / 1750) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_M1_lp_num {z : ℝ} (hz0 : 0 ≤ z) (_hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < 1849 / 240000 * z ^ 9 + 211087 / 57600 * z ^ 8 + 1611969733 / 8640000 * z ^ 7
      + 1225172772131 / 743040000 * z ^ 6 + 9396550490321 / 1486080000 * z ^ 5
      + 37770136548421 / 2972160000 * z ^ 4 + 1858992289921 / 132096000 * z ^ 3
      + 1318963798451 / 158515200 * z ^ 2 + 737605973 / 330240 * z + 20987441 / 176128 := by
  positivity


theorem lro_A_M1_lp_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    (-7 / 216 : ℝ) - (2 * lrb2 x (24 / 43) ((6 * x + 443) / 600) + 6 * lrb3 x (24 / 43) ((6
      * x + 443) / 600) / x) = (1849 / 240000 * (x - (3 / 2 : ℝ)) ^ 9 + 211087 / 57600 * (x
      - (3 / 2 : ℝ)) ^ 8 + 1611969733 / 8640000 * (x - (3 / 2 : ℝ)) ^ 7 + 1225172772131
      / 743040000 * (x - (3 / 2 : ℝ)) ^ 6 + 9396550490321 / 1486080000 * (x - (3 / 2
      : ℝ)) ^ 5 + 37770136548421 / 2972160000 * (x - (3 / 2 : ℝ)) ^ 4 + 1858992289921
      / 132096000 * (x - (3 / 2 : ℝ)) ^ 3 + 1318963798451 / 158515200 * (x - (3 / 2 : ℝ)) ^ 2
      + 737605973 / 330240 * (x - (3 / 2 : ℝ)) + 20987441 / 176128) / ((x) * (x + 1) ^ 2
      * (43 * x - 24) ^ 2) := by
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
  have hd10 : 43 * x - 24 ≠ 0 := by nlinarith
  have hd11 : x * 43 - 24 ≠ 0 := by nlinarith
  have hd12 : -24 + x * 43 ≠ 0 := by nlinarith
  have hd13 : -24 + 43 * x ≠ 0 := by nlinarith
  have hd14 : x - 24 / 43 ≠ 0 := by nlinarith
  field_simp
  ring

theorem lro_A_M1_lp {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (2 * lrb2 x (24 / 43) ((6 * x + 443) / 600) + 6 * lrb3 x (24 / 43) ((6 * x + 443) / 600)
      / x) < (-7 / 216 : ℝ) := by
  have hid := lro_A_M1_lp_id h0 h1
  have hn := lro_A_M1_lp_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < x := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 43 * x - 24 := by nlinarith
  have hD : 0 < (x) * (x + 1) ^ 2 * (43 * x - 24) ^ 2
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 2))
  have : 0 < (-7 / 216 : ℝ) - (2 * lrb2 x (24 / 43) ((6 * x + 443) / 600) + 6 * lrb3 x (24
    / 43) ((6 * x + 443) / 600) / x) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_T65_lp_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -6352409180881 / 1492992000 * z ^ 10 - 10145693389676737 / 22394880000 * z ^ 9
      - 1467114258628130131 / 134369280000 * z ^ 8 - 31476384705322691963 / 268738560000
      * z ^ 7 - 2456211088932800731 / 3732480000 * z ^ 6 - 462368348352065675369179
      / 231115161600000 * z ^ 5 - 1456436608858455302843747 / 462230323200000 * z ^ 4
      - 650406494740280910286549 / 308153548800000 * z ^ 3 + 7125472700945088425707
      / 45652377600000 * z ^ 2 + 84969041981620656989 / 84541440000 * z + 6348518922311121121
      / 16908288000 := by
  nlinarith only [hz0, hz1, lro_pow_succ_le_half hz0 hz1 1, lro_pow_succ_le_half hz0 hz1 2,
    lro_pow_succ_le_half hz0 hz1 3,
    lro_pow_succ_le_half hz0 hz1 4,
    lro_pow_succ_le_half hz0 hz1 5,
    lro_pow_succ_le_half hz0 hz1 6,
    lro_pow_succ_le_half hz0 hz1 7,
    lro_pow_succ_le_half hz0 hz1 8,
    lro_pow_succ_le_half hz0 hz1 9]

theorem lro_A_T65_lp_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (6 / 5) (x + 24 / 43 * (6 / 5 - 1)) ((6 * x + 443) / 600) - (0 : ℝ)
      = (-6352409180881 / 1492992000 * (x - (3 / 2 : ℝ)) ^ 10 - 10145693389676737
      / 22394880000 * (x - (3 / 2 : ℝ)) ^ 9 - 1467114258628130131 / 134369280000 * (x - (3
      / 2 : ℝ)) ^ 8 - 31476384705322691963 / 268738560000 * (x - (3 / 2 : ℝ)) ^ 7
      - 2456211088932800731 / 3732480000 * (x - (3 / 2 : ℝ)) ^ 6 - 462368348352065675369179
      / 231115161600000 * (x - (3 / 2 : ℝ)) ^ 5 - 1456436608858455302843747 / 462230323200000
      * (x - (3 / 2 : ℝ)) ^ 4 - 650406494740280910286549 / 308153548800000 * (x - (3 / 2
      : ℝ)) ^ 3 + 7125472700945088425707 / 45652377600000 * (x - (3 / 2 : ℝ)) ^ 2
      + 84969041981620656989 / 84541440000 * (x - (3 / 2 : ℝ)) + 6348518922311121121
      / 16908288000) /
      ((215 * x + 282) * (x + 1) ^ 2 * (43 * x + 237) ^ 3) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (6 / 5) + (x + 24 / 43 * (6 / 5 - 1)) = (215 * x + 282) / (215 : ℝ) by ring,
    show 2 * ((215 * x + 282) / (215 : ℝ)) + 7 * (6 / 5) = (43 * x + 237) / (43 / 2 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 215 * x + 282 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 43 * x + 237 ≠ 0 := by nlinarith
  have hp0 : 215 * x + 282 ≠ 0 := by nlinarith
  have hq0 : 43 * x + 237 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 215 * x + 282 = p at hp0 ⊢
  generalize hq : 43 * x + 237 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_T65_lp {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (6 / 5) (x + 24 / 43 * (6 / 5 - 1)) ((6 * x + 443) / 600) := by
  have hid := lro_A_T65_lp_id h0 h1
  have hn := lro_A_T65_lp_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 215 * x + 282 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 43 * x + 237 := by nlinarith
  have hD : 0 < (215 * x + 282) * (x + 1) ^ 2 * (43 * x + 237) ^ 3
    := (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3))
  have : 0 < lroF1 x (6 / 5) (x + 24 / 43 * (6 / 5 - 1)) ((6 * x + 443) / 600) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith


theorem lro_A_Tx_lp_num {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ (1 / 2 : ℝ)) :
    (0 : ℝ) < -1555628371 / 32000 * z ^ 14 + 324674108833 / 240000 * z ^ 13 + 25313254578863
      / 2880000 * z ^ 12 - 2433915003218687 / 13760000 * z ^ 11 - 7192046535104048249
      / 2972160000 * z ^ 10 - 8365875103892861231 / 619200000 * z ^ 9
      - 1940783226185651943433 / 44582400000 * z ^ 8 - 3943347802635742811839 / 44582400000
      * z ^ 7 - 27066341616685974076237 / 237772800000 * z ^ 6 - 29880571670704515332723
      / 356659200000 * z ^ 5 - 22530936300360567913583 / 1426636800000 * z ^ 4
      + 14816268053400678815923 / 475545600000 * z ^ 3 + 4462674099212332602023
      / 140902400000 * z ^ 2 + 91077233036829269157 / 7045120000 * z + 22732782718867281
      / 11008000 := by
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
    pow_nonneg hz0 12,
    pow_nonneg hz0 13,
    lro_pow_succ_le_half hz0 hz1 13]

theorem lro_A_Tx_lp_id {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (_h1 : x ≤ (2 : ℝ)) :
    lroF1 x (x) (x + 24 / 43 * (x - 1)) ((6 * x + 443) / 600) - (0 : ℝ) = (-1555628371
      / 32000 * (x - (3 / 2 : ℝ)) ^ 14 + 324674108833 / 240000 * (x - (3 / 2 : ℝ)) ^ 13
      + 25313254578863 / 2880000 * (x - (3 / 2 : ℝ)) ^ 12 - 2433915003218687 / 13760000 * (x
      - (3 / 2 : ℝ)) ^ 11 - 7192046535104048249 / 2972160000 * (x - (3 / 2 : ℝ)) ^ 10
      - 8365875103892861231 / 619200000 * (x - (3 / 2 : ℝ)) ^ 9 - 1940783226185651943433
      / 44582400000 * (x - (3 / 2 : ℝ)) ^ 8 - 3943347802635742811839 / 44582400000 * (x - (3
      / 2 : ℝ)) ^ 7 - 27066341616685974076237 / 237772800000 * (x - (3 / 2 : ℝ)) ^ 6
      - 29880571670704515332723 / 356659200000 * (x - (3 / 2 : ℝ)) ^ 5
      - 22530936300360567913583 / 1426636800000 * (x - (3 / 2 : ℝ)) ^ 4
      + 14816268053400678815923 / 475545600000 * (x - (3 / 2 : ℝ)) ^ 3
      + 4462674099212332602023 / 140902400000 * (x - (3 / 2 : ℝ)) ^ 2 + 91077233036829269157
      / 7045120000 * (x - (3 / 2 : ℝ)) + 22732782718867281 / 11008000) /
      ((55 * x - 12) * (x + 1) ^ 2 * (521 * x - 48) ^ 3 * (x) ^ 4) := by
  rw [lro_F1_expl (by nlinarith) (by nlinarith) (by nlinarith)]
  rw [show (x) + (x + 24 / 43 * (x - 1)) = (55 * x - 12) / (43 / 2 : ℝ) by ring,
    show 2 * ((55 * x - 12) / (43 / 2 : ℝ)) + 7 * (x) = (521 * x - 48) / (43 : ℝ) by ring]
  simp only [lroM, lroJ, lroK, ssE0, ssDg]
  have hd0 : 55 * x - 12 ≠ 0 := by nlinarith
  have hd1 : x + 1 ≠ 0 := by nlinarith
  have hd2 : 521 * x - 48 ≠ 0 := by nlinarith
  have hd3 : x ≠ 0 := by nlinarith
  have hp0 : 55 * x - 12 ≠ 0 := by nlinarith
  have hq0 : 521 * x - 48 ≠ 0 := by nlinarith
  have hx0' : x ≠ 0 := by nlinarith
  have hS0 : 1 + x ≠ 0 := by nlinarith
  generalize hp : 55 * x - 12 = p at hp0 ⊢
  generalize hq : 521 * x - 48 = q at hq0 ⊢
  field_simp
  subst hp hq
  ring

theorem lro_A_Tx_lp {x : ℝ} (h0 : (3 / 2 : ℝ) ≤ x) (h1 : x ≤ (2 : ℝ)) :
    (0 : ℝ) < lroF1 x (x) (x + 24 / 43 * (x - 1)) ((6 * x + 443) / 600) := by
  have hid := lro_A_Tx_lp_id h0 h1
  have hn := lro_A_Tx_lp_num (z := x - (3 / 2 : ℝ)) (by linarith) (by linarith)
  have hP0 : 0 < 55 * x - 12 := by nlinarith
  have hP1 : 0 < x + 1 := by nlinarith
  have hP2 : 0 < 521 * x - 48 := by nlinarith
  have hP3 : 0 < x := by nlinarith
  have hD : 0 < (55 * x - 12) * (x + 1) ^ 2 * (521 * x - 48) ^ 3 * (x) ^ 4
    := (mul_pos (mul_pos (mul_pos hP0 (pow_pos hP1 2)) (pow_pos hP2 3)) (pow_pos hP3 4))
  have : 0 < lroF1 x (x) (x + 24 / 43 * (x - 1)) ((6 * x + 443) / 600) - (0 : ℝ) := by
    rw [hid]; exact div_pos (by linarith) hD
  linarith

end SmoothedOctagon
