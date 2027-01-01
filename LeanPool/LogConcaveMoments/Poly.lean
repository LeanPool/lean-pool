/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Polynomial inequality behind the endpoint estimate for truncated exponentials. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments

lemma c0_nonneg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < 16 * a ^ 19 / 375 + 4552 * a ^ 18 / 30375
    + 12112 * a ^ 17 / 30375 + 30256 * a ^ 16 / 30375 + 15748 * a ^ 15 / 10125 + 12136
        * a ^ 14 / 6075 + 15488 * a ^ 13 / 6075
    + 18136 * a ^ 12 / 6075 + 39008 * a ^ 11 / 6075 + 5248 * a ^ 10 / 405 + 208 * a ^ 9 / 15 + 64
        * a ^ 8 / 9 + 4 * a ^ 7 / 3 := by
  have h2 : 0 < 1 - a := by linarith
  have : 16 * a ^ 19 / 375 + 4552 * a ^ 18 / 30375 + 12112 * a ^ 17 / 30375 + 30256
      * a ^ 16 / 30375 + 15748 * a ^ 15 / 10125
      + 12136 * a ^ 14 / 6075 + 15488 * a ^ 13 / 6075 + 18136 * a ^ 12 / 6075 + 39008
          * a ^ 11 / 6075 + 5248 * a ^ 10 / 405
      + 208 * a ^ 9 / 15 + 64 * a ^ 8 / 9 + 4 * a ^ 7 / 3 = a ^ 7 * (4 / 3 * a ^ 0 * (1 - a) ^ 12
          + 208 / 9 * a ^ 1 * (1 - a) ^ 11
      + 8104 / 45 * a ^ 2 * (1 - a) ^ 10 + 338608 / 405 * a ^ 3 * (1 - a) ^ 9 + 15675788 / 6075
          * a ^ 4 * (1 - a) ^ 8
      + 6788824 / 1215 * a ^ 5 * (1 - a) ^ 7 + 52980344 / 6075 * a ^ 6 * (1 - a) ^ 6
          + 60191168 / 6075 * a ^ 7 * (1 - a) ^ 5
      + 82570648 / 10125 * a ^ 8 * (1 - a) ^ 4 + 144627272 / 30375 * a ^ 9 * (1 - a) ^ 3
          + 57196744 / 30375 * a ^ 10 * (1 - a) ^ 2
      + 2777608 / 6075 * a ^ 11 * (1 - a) ^ 1 + 21208 / 405 * a ^ 12 * (1 - a) ^ 0) := by ring
  rw [this]; positivity

lemma cend_nonneg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < 16 * a ^ 19 / 375 + 8392 * a ^ 18 / 30375
    + 36112 * a ^ 17 / 30375 + 98896 * a ^ 16 / 30375 + 68308 * a ^ 15 / 10125 + 72896
        * a ^ 14 / 6075 + 18232 * a ^ 13 / 1215
    + 58916 * a ^ 12 / 6075 - 11752 * a ^ 11 / 2025 - 3604 * a ^ 10 / 135 - 10984 * a ^ 9 / 405
        + 8 * a ^ 8 / 9 + 16 * a ^ 7
    + 20 * a ^ 6 / 3 := by
  have h2 : 0 < 1 - a := by linarith
  have : 16 * a ^ 19 / 375 + 8392 * a ^ 18 / 30375 + 36112 * a ^ 17 / 30375 + 98896
      * a ^ 16 / 30375 + 68308 * a ^ 15 / 10125
      + 72896 * a ^ 14 / 6075 + 18232 * a ^ 13 / 1215 + 58916 * a ^ 12 / 6075 - 11752
          * a ^ 11 / 2025 - 3604 * a ^ 10 / 135
      - 10984 * a ^ 9 / 405 + 8 * a ^ 8 / 9 + 16 * a ^ 7 + 20 * a ^ 6 / 3 = a ^ 6 * (20 / 3
          * a ^ 0 * (1 - a) ^ 22
      + 488 / 3 * a ^ 1 * (1 - a) ^ 21 + 16892 / 9 * a ^ 2 * (1 - a) ^ 20 + 5515016 / 405 * a ^ 3
          * (1 - a) ^ 19
      + 28217792 / 405 * a ^ 4 * (1 - a) ^ 18 + 541098848 / 2025 * a ^ 5 * (1 - a) ^ 17
          + 4840905884 / 6075 * a ^ 6 * (1 - a) ^ 16
      + 2298100952 / 1215 * a ^ 7 * (1 - a) ^ 15 + 22034841056 / 6075 * a ^ 8 * (1 - a) ^ 14
      + 172216182244 / 30375 * a ^ 9 * (1 - a) ^ 13 + 73440812516 / 10125 * a ^ 10 * (1 - a) ^ 12
      + 230611471616 / 30375 * a ^ 11 * (1 - a) ^ 11 + 21833300056 / 3375 * a ^ 12 * (1 - a) ^ 10
      + 44950480372 / 10125 * a ^ 13 * (1 - a) ^ 9 + 24385154644 / 10125 * a ^ 14 * (1 - a) ^ 8
      + 30393179992 / 30375 * a ^ 15 * (1 - a) ^ 7 + 9137819516 / 30375 * a ^ 16 * (1 - a) ^ 6
      + 1769305204 / 30375 * a ^ 17 * (1 - a) ^ 5 + 159327136 / 30375 * a ^ 18 * (1 - a) ^ 4
          + 183032 / 3375 * a ^ 19 * (1 - a) ^ 3
      + 6353864 / 30375 * a ^ 20 * (1 - a) ^ 2 + 196828 / 2025 * a ^ 21 * (1 - a) ^ 1 + 328 / 27
          * a ^ 22 * (1 - a) ^ 0) := by ring
  rw [this]; positivity

lemma c2_nonneg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < -64 * a ^ 14 / 225 - 304 * a ^ 13 / 225
    - 832 * a ^ 12 / 225
    - 204 * a ^ 11 / 25 - 1408 * a ^ 10 / 75 - 1196 * a ^ 9 / 45 - 76 * a ^ 8 / 3 - 256
        * a ^ 7 / 45 + 196 * a ^ 6 / 5 + 44 * a ^ 5
    + 12 * a ^ 4 := by
  have h2 : 0 < 1 - a := by linarith
  have : -64 * a ^ 14 / 225 - 304 * a ^ 13 / 225 - 832 * a ^ 12 / 225 - 204 * a ^ 11 / 25 - 1408
      * a ^ 10 / 75 - 1196 * a ^ 9 / 45
      - 76 * a ^ 8 / 3 - 256 * a ^ 7 / 45 + 196 * a ^ 6 / 5 + 44 * a ^ 5 + 12 * a ^ 4 = a ^ 4
          * (12 * a ^ 0 * (1 - a) ^ 10
      + 164 * a ^ 1 * (1 - a) ^ 9 + 4876 / 5 * a ^ 2 * (1 - a) ^ 8 + 149936 / 45 * a ^ 3 * (1
          - a) ^ 7 + 65236 / 9 * a ^ 4 * (1 - a) ^ 6
      + 470932 / 45 * a ^ 5 * (1 - a) ^ 5 + 755792 / 75 * a ^ 6 * (1 - a) ^ 4 + 1412188 / 225
          * a ^ 7 * (1 - a) ^ 3
      + 520996 / 225 * a ^ 8 * (1 - a) ^ 2 + 89228 / 225 * a ^ 9 * (1 - a) ^ 1 + 16 / 3 * a ^ 10
          * (1 - a) ^ 0) := by ring
  rw [this]; positivity

lemma c3_nonneg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < -32 * a ^ 12 / 225 - 104 * a ^ 11 / 225
    - 284 * a ^ 10 / 225
    - 8 * a ^ 9 / 3 - 452 * a ^ 8 / 45 - 592 * a ^ 7 / 45 - 536 * a ^ 6 / 45 + 4 * a ^ 5 / 9 + 100
        * a ^ 4 / 3 + 24 * a ^ 3 := by
  have h2 : 0 < 1 - a := by linarith
  have : -32 * a ^ 12 / 225 - 104 * a ^ 11 / 225 - 284 * a ^ 10 / 225 - 8 * a ^ 9 / 3 - 452
      * a ^ 8 / 45 - 592 * a ^ 7 / 45
      - 536 * a ^ 6 / 45 + 4 * a ^ 5 / 9 + 100 * a ^ 4 / 3 + 24 * a ^ 3 = a ^ 3 * (24 * a ^ 0 * (1
          - a) ^ 9 + 748 / 3 * a ^ 1 * (1 - a) ^ 8
      + 10180 / 9 * a ^ 2 * (1 - a) ^ 7 + 44108 / 15 * a ^ 3 * (1 - a) ^ 6 + 216692 / 45 * a ^ 4
          * (1 - a) ^ 5 + 25592 / 5 * a ^ 5 * (1 - a) ^ 4
      + 17428 / 5 * a ^ 6 * (1 - a) ^ 3 + 321056 / 225 * a ^ 7 * (1 - a) ^ 2 + 66908 / 225 * a ^ 8
          * (1 - a) ^ 1 + 272 / 15 * a ^ 9 * (1 - a) ^ 0)
      := by ring
  rw [this]; positivity

lemma c4_nonneg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < -32 * a ^ 6 / 15 - 4 * a ^ 5 / 5 + 2
    * a ^ 4 / 3 + 20 * a ^ 3 / 3
    + 18 * a ^ 2 + 9 * a := by
  have h2 : 0 < 1 - a := by linarith
  have : -32 * a ^ 6 / 15 - 4 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 20 * a ^ 3 / 3 + 18 * a ^ 2 + 9 * a
      = a ^ 1 * (9 * a ^ 0 * (1 - a) ^ 5
      + 63 * a ^ 1 * (1 - a) ^ 4 + 506 / 3 * a ^ 2 * (1 - a) ^ 3 + 656 / 3 * a ^ 3 * (1 - a) ^ 2
          + 2063 / 15 * a ^ 4 * (1 - a) ^ 1
      + 157 / 5 * a ^ 5 * (1 - a) ^ 0) := by ring
  rw [this]; positivity

lemma poly_v {a v : ℝ} (h0 : 0 < a) (h1 : a < 1) (hv : 0 ≤ v) (hv1 : v ≤ 1 - 2 / 3 * a ^ 2) :
    0 < 9 * (4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a) * ((2 / 3 * a ^ 2
        + v) ^ 2 + (2 * a ^ 7 / 15 + 2 * a ^ 6 / 15 + 2 * a ^ 5 / 5
        + 2 * a ^ 4 / 3 + 2 * a ^ 3 / 3)) ^ 2 - 6 * (a + (2 / 3 * a ^ 2 + v)) ^ 2 * (4
            * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3
        + 2 * a ^ 3 / 3) * ((2 / 3 * a ^ 2 + v) ^ 2 + (4 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2
            * a ^ 4 / 3 + 2 * a ^ 3 / 3))
      - (a + (2 / 3 * a ^ 2 + v)) ^ 3 * (4 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 2
          * a ^ 3 / 3) * ((4 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3
          + 2 * a ^ 3 / 3) + 2 * ((a + (2 / 3 * a ^ 2 + v)) + (2 * a ^ 6 / 15 + 4 * a ^ 5 / 15 + 2
              * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a)))
          := by
  have e0 := c0_nonneg h0 h1
  have ee := cend_nonneg h0 h1
  have e2 := c2_nonneg h0 h1
  have e3 := c3_nonneg h0 h1
  have e4 := c4_nonneg h0 h1
  set C0 := 16 * a ^ 19 / 375 + 4552 * a ^ 18 / 30375 + 12112 * a ^ 17 / 30375 + 30256
      * a ^ 16 / 30375 + 15748 * a ^ 15 / 10125
      + 12136 * a ^ 14 / 6075 + 15488 * a ^ 13 / 6075 + 18136 * a ^ 12 / 6075 + 39008
          * a ^ 11 / 6075 + 5248 * a ^ 10 / 405
      + 208 * a ^ 9 / 15 + 64 * a ^ 8 / 9 + 4 * a ^ 7 / 3 with hC0
  set C1 := -128 * a ^ 16 / 675 - 32 * a ^ 15 / 27 - 496 * a ^ 14 / 135 - 2152 * a ^ 13 / 225
      - 8308 * a ^ 12 / 405
      - 7432 * a ^ 11 / 225 - 3308 * a ^ 10 / 81 - 2528 * a ^ 9 / 81 - 16 * a ^ 8 / 9 + 44
          * a ^ 7 / 3 + 20 * a ^ 6 / 3 with hC1
  set C2 := -64 * a ^ 14 / 225 - 304 * a ^ 13 / 225 - 832 * a ^ 12 / 225 - 204 * a ^ 11 / 25
      - 1408 * a ^ 10 / 75 - 1196 * a ^ 9 / 45
      - 76 * a ^ 8 / 3 - 256 * a ^ 7 / 45 + 196 * a ^ 6 / 5 + 44 * a ^ 5 + 12 * a ^ 4 with hC2
  set C3 := -32 * a ^ 12 / 225 - 104 * a ^ 11 / 225 - 284 * a ^ 10 / 225 - 8 * a ^ 9 / 3 - 452
      * a ^ 8 / 45 - 592 * a ^ 7 / 45
      - 536 * a ^ 6 / 45 + 4 * a ^ 5 / 9 + 100 * a ^ 4 / 3 + 24 * a ^ 3 with hC3
  set C4 := -32 * a ^ 6 / 15 - 4 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 20 * a ^ 3 / 3 + 18 * a ^ 2 + 9
      * a with hC4
  have hw : 0 < 1 - 2 / 3 * a ^ 2 := by
    have hsquare := mul_nonneg h0.le (sub_nonneg.mpr h1.le)
    nlinarith only [h1, hsquare]
  have ee' : 0 < C0 + C1 * (1 - 2 / 3 * a ^ 2) := by
    refine lt_of_lt_of_eq ee ?_
    rw [hC0, hC1]; ring
  have key : 0 < C0 + C1 * v := by
    have : (1 - 2 / 3 * a ^ 2) * (C0 + C1 * v) = (1 - 2 / 3 * a ^ 2 - v) * C0 + v * (C0 + C1 * (1
        - 2 / 3 * a ^ 2)) := by ring
    have h3 : 0 < (1 - 2 / 3 * a ^ 2) * (C0 + C1 * v) := by
      rw [this]
      rcases hv.eq_or_lt with h | h
      · subst h; simpa using mul_pos hw e0
      · have := mul_pos h ee'
        have := mul_nonneg (sub_nonneg.2 hv1) e0.le
        linarith
    exact (mul_pos_iff_of_pos_left hw).1 h3
  have : 0 < C0 + C1 * v + C2 * v ^ 2 + C3 * v ^ 3 + C4 * v ^ 4 := by
    have := mul_nonneg e2.le (pow_nonneg hv 2)
    have := mul_nonneg e3.le (pow_nonneg hv 3)
    have := mul_nonneg e4.le (pow_nonneg hv 4)
    linarith
  refine lt_of_lt_of_eq this ?_
  rw [hC0, hC1, hC2, hC3, hC4]; ring

/-- The endpoint inequality, with `K` and `R` only known through polynomial bounds. -/
lemma poly_main {a G K R : ℝ} (h0 : 0 < a) (h1 : a < 1) (hG : 2 / 3 * a ^ 2 ≤ G) (hG1 : G ≤ 1)
    (hK0 : 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a ≤ K) (hK1 : K ≤ 2
        * a ^ 6 / 15 + 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3
        + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a) (hR0 : 2 * a ^ 7 / 15 + 2 * a ^ 6 / 15 + 2 * a ^ 5 / 5
            + 2 * a ^ 4 / 3 + 2 * a ^ 3 / 3
        ≤ R) (hR1 : R ≤ 4 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 2 * a ^ 3 / 3) :
    0 < 9 * K * (G ^ 2 + R) ^ 2 - 6 * (a + G) ^ 2 * R * (G ^ 2 + R) - (a + G) ^ 3 * R * (R + 2
        * ((a + G) + K)) := by
  have h := poly_v (v := G - 2 / 3 * a ^ 2) h0 h1 (by linarith) (by linarith)
  have e : 2 / 3 * a ^ 2 + (G - 2 / 3 * a ^ 2) = G := by ring
  rw [e] at h
  have hKp : 0 ≤ 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a := by positivity
  have hRp : 0 ≤ 2 * a ^ 7 / 15 + 2 * a ^ 6 / 15 + 2 * a ^ 5 / 5 +
      2 * a ^ 4 / 3 + 2 * a ^ 3 / 3 := by positivity
  generalize 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a = K0 at *
  generalize 2 * a ^ 6 / 15 + 4 * a ^ 5 / 15 + 2 * a ^ 4 / 3 + 4 * a ^ 3 / 3 + 2 * a ^ 2 + a
      = K1 at *
  generalize 2 * a ^ 7 / 15 + 2 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 2 * a ^ 3 / 3
      = R0 at *
  generalize 4 * a ^ 6 / 15 + 2 * a ^ 5 / 5 + 2 * a ^ 4 / 3 + 2 * a ^ 3 / 3 = R1 at *
  have hGp : 0 ≤ G := le_trans (by positivity) hG
  have hR : 0 ≤ R := hRp.trans hR0
  have hK' : 0 ≤ K := hKp.trans hK0
  have hR1' : 0 ≤ R1 := hR.trans hR1
  have t1 : 9 * K0 * (G ^ 2 + R0) ^ 2 ≤ 9 * K * (G ^ 2 + R) ^ 2 := by gcongr
  have t2 : 6 * (a + G) ^ 2 * R * (G ^ 2 + R) ≤ 6 * (a + G) ^ 2 * R1 * (G ^ 2 + R1) := by gcongr
  have t3 : (a + G) ^ 3 * R * (R + 2 * ((a + G) + K)) ≤ (a + G) ^ 3 * R1 * (R1 + 2 * ((a + G)
      + K1)) := by gcongr
  linarith only [h, t1, t2, t3]

end LogConcaveMoments
