/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Lp829Spherical
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bAnalyticSound
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5bFastA
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5bFastB
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b6404645741
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5bExtRoots
public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.Slim.DeltaXCorners
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.Lp232Concave
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.W5b2608Mono

/-!
# W5b Close

Kepler.Nli.Tier1Diet.W64b5b.W5bClose — Wave W5b Drop-In Replacements for 7 LP Inequalities
(`8293089898`, `2513405547`, `6404645741`, `1968758929`, `6723997360`, `2608321088x`, `3508342905`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 FoldI deltaXY boxValidB)
open Kepler.Assembly (x1DeltaY delta4SquaredY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Tier1Diet.AnalyticExt
open Kepler.Nli.Tier1Diet.W64b5b.W5bAnalytic
open Kepler.Nli.Slim.DeltaXCorners (deltaX_pos_of_allCornersDeltaXZ)


/-! ## 1. Analytic `W5bSpec` Helpers -/

private theorem mem_tBox_vec6 {b : CBox6} {y1 y2 y3 y4 y5 y6 : ℝ}
    (h0 : (qrToQ (b.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (b.hi 0) : ℝ))
    (h1 : (qrToQ (b.lo 1) : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ (b.hi 1) : ℝ))
    (h2 : (qrToQ (b.lo 2) : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ (b.hi 2) : ℝ))
    (h3 : (qrToQ (b.lo 3) : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ (b.hi 3) : ℝ))
    (h4 : (qrToQ (b.lo 4) : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ (b.hi 4) : ℝ))
    (h5 : (qrToQ (b.lo 5) : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ (b.hi 5) : ℝ)) :
    (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) := by
  intro i
  fin_cases i <;> simp only [tBox, vec6] <;> assumption

/-! ## 2. Analytic Box Helpers (`upsX`, `deltaX4`, `scoutTaum` Collapse) -/

private theorem upsX_heron (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  unfold upsX; ring

private theorem upsX_pos_tri {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 71 / 50 ≤ c ∧ c ≤ 39 / 10) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_heron]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < -a + b + c := by linarith
  positivity

private theorem h2h0_val : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
private theorem pos_rat_nn {a b : ℕ} : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) := div_nonneg (Nat.cast_nonneg a)
  (Nat.cast_nonneg b)
private theorem qr2_val : (qrToQ (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 := by norm_num [qrToQ_def]
private theorem qr252_val : (qrToQ (⟨63, 24⟩ : OxI.QR) : ℝ) = 63 / 25 := by norm_num [qrToQ_def]
private theorem qr301_val : (qrToQ (⟨301, 99⟩ : OxI.QR) : ℝ) = 301 / 100 := by norm_num [qrToQ_def]
private theorem qr336_val : (qrToQ (⟨84, 24⟩ : OxI.QR) : ℝ) = 84 / 25 := by norm_num [qrToQ_def]
private theorem qr39_val : (qrToQ (⟨39, 9⟩ : OxI.QR) : ℝ) = 39 / 10 := by norm_num [qrToQ_def]
private theorem qr98_val : (qrToQ (⟨98, 0⟩ : OxI.QR) : ℝ) = 98 := by norm_num [qrToQ_def]
private theorem qr0_val : (qrToQ (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrToQ_def]
private theorem qr7573_val : (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) = 7573 / 10000 := by norm_num
  [qrToQ_def]
private theorem v2_qrToQ_eq (q : OxI.QR) : (V2Sound.qrToQ q : ℝ) = (qrToQ q : ℝ) := by
  rw [qrToQ_def]; unfold V2Sound.qrToQ; norm_cast

private theorem sq_mem_bounds {z lo hi a b : ℝ} (hlo0 : 0 ≤ lo) (h1 : lo ≤ z) (h2 : z ≤ hi)
    (ha : a ≤ lo * lo) (hb : hi * hi ≤ b) : a ≤ z * z ∧ z * z ≤ b :=
  ⟨le_trans ha (mul_self_le_mul_self hlo0 h1), le_trans (mul_self_le_mul_self (le_trans hlo0 h1) h2)
    hb⟩

private theorem sq_mem_252 {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 :=
  sq_mem_bounds (by norm_num) h.1 h.2 (by norm_num) (by norm_num)

private theorem sq_mem_39 {z : ℝ} (h : 301 / 100 ≤ z ∧ z ≤ 39 / 10) :
    90601 / 10000 ≤ z * z ∧ z * z ≤ 1521 / 100 :=
  sq_mem_bounds (by norm_num) h.1 h.2 (by norm_num) (by norm_num)

private theorem sq_mem_252_301 {z : ℝ} (h : 63 / 25 ≤ z ∧ z ≤ 301 / 100) :
    3969 / 625 ≤ z * z ∧ z * z ≤ 90601 / 10000 :=
  sq_mem_bounds (by norm_num) h.1 h.2 (by norm_num) (by norm_num)

private theorem mul_mem_252_252 {a b : ℝ} (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) :
    4 ≤ a * b :=
  le_trans (by norm_num) (mul_le_mul ha.1 hb.1 (by norm_num) (by linarith))

private theorem deltaX4_pos_829 {x1 x2 x3 t x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625) (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625) (ht : 2 ≤ t ∧ t ≤ 3969 / 625)
    (h5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 1521 / 100) (h6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    0 < deltaX4 x1 x2 x3 t x5 x6 := by
  have hdecomp : deltaX4 x1 x2 x3 t x5 x6 = deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6
      + (x1 + x5 - x3) * (x2 - 4) + (x1 + x6 - 4) * (x3 - 4)
      + (x1 + 4 - x6) * (x5 - 90601 / 10000) + 2 * x1 * (3969 / 625 - t) := by unfold deltaX4; ring
  have hbase : 0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6 := by
    have hq_id : deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6 =
        (x1 - 4) * (3969 / 625 - x1) + (x1 - 4) * (x6 - 4) +
        (19911 / 10000) * (3969 / 625 - x1) + (10601 / 10000) * (3969 / 625 - x6) +
        16040093 / 1562500 := by unfold deltaX4; ring
    have hpos_c : 0 ≤ (x1 - 4) * (3969 / 625 - x1) := mul_nonneg (by linarith) (by linarith)
    have hpos_d : 0 ≤ (x1 - 4) * (x6 - 4) := mul_nonneg (by linarith) (by linarith)
    linarith [hq_id, hpos_c, hpos_d]
  have h1' : 0 ≤ (x1 + x5 - x3) * (x2 - 4) := mul_nonneg (by linarith) (by linarith)
  have h2' : 0 ≤ (x1 + x6 - 4) * (x3 - 4) := mul_nonneg (by linarith) (by linarith)
  have h3' : 0 ≤ (x1 + 4 - x6) * (x5 - 90601 / 10000) := mul_nonneg (by linarith) (by linarith)
  have h4' : 0 ≤ 2 * x1 * (3969 / 625 - t) := mul_nonneg (by linarith) (by linarith)
  linarith

private theorem deltaX4_2_pos_829_y42 {x1 x2 x3 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625) (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625) (h5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 1521 / 100)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    0 < deltaX4 x3 x1 x2 x6 4 x5 := by
  rw [show deltaX4 x3 x1 x2 x6 4 x5 = x3 * (x1 + x2 + 4 + x5 - 2 * x6 - x3) + (x5 - x1) * (x2 - 4)
    by unfold deltaX4; ring]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg (by linarith) (by
    linarith))

private theorem deltaX_concave_seg {x1 x2 x3 a b t x5 x6 : ℝ}
    (hx1 : 0 < x1) (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 < deltaX x1 x2 x3 a x5 x6) (hb : 0 < deltaX x1 x2 x3 b x5 x6) :
    0 < deltaX x1 x2 x3 t x5 x6 := by
  rcases eq_or_lt_of_le (le_trans hat htb) with rfl | hab
  · rwa [le_antisymm htb hat]
  · have hid : (b - a) * deltaX x1 x2 x3 t x5 x6 =
        (b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6 + (b - a) * x1 * (t -
          a) * (b - t) := by
      unfold deltaX; ring
    have h1 : 0 ≤ (b - a) * x1 * (t - a) * (b - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hx1.le) (by linarith)) (by linarith)
    have h2 : 0 < (b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6 := by
      rcases eq_or_lt_of_le hat with rfl | hgt
      · simpa using mul_pos (sub_pos.mpr hab) ha
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos (sub_pos.mpr hgt)
        hb)
    exact pos_of_mul_pos_right (by linarith) (sub_pos.mpr hab).le

private theorem scout_hr2_hr3 {cTan : ℝ} (hc : 833 / 1000 ≤ cTan) {x : Fin 6 → ℝ}
    (h1 : 2 ≤ x 0 ∧ x 0 ≤ 63 / 25) (h2 : 2 ≤ x 1 ∧ x 1 ≤ 63 / 25) (h3 : 2 ≤ x 2 ∧ x 2 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10) (h6 : 2 ≤ x 5 ∧ x 5 ≤ 63 / 25) :
    let x1 := x 0 * x 0
    let x2 := x 1 * x 1
    let x3 := x 2 * x 2
    let x5 := x 4 * x 4
    let x6 := x 5 * x 5
    let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
    let s126 := Real.sqrt (4 * x1 * x2 - p126 * p126); let s135 := Real.sqrt (4 * x1 * x3 - p135 *
      p135)
    (0 < 2 * Real.sqrt cTan * (x 0 * x 1) * s135) ∧ (0 < 2 * Real.sqrt cTan * (x 0 * x 2) * s126) ∧
    (Real.sqrt (1 + cTan) * (p135 * s126) - p126 * s135 < 2 * Real.sqrt cTan * (x 0 * x 1) * s135) ∧
    (0 < (Real.sqrt (1 + cTan) * (p126 * s135) - p135 * s126) + 2 * Real.sqrt cTan * (x 0 * x 2) *
      s126) := by
  intro x1 x2 x3 x5 x6 p135 p126 s126 s135
  have hx1 := sq_mem_252 h1; have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hx5 := sq_mem_39 h5; have hx6 := sq_mem_252 h6
  have hx0p : 0 < x 0 := by linarith
  have hx1p : 0 < x 1 := by linarith
  have hx2p : 0 < x 2 := by linarith
  have hu126 : 0 < 4 * x1 * x2 - p126 * p126 := by
    have := upsX_pos_tri h1 h2 (c := x 5) ⟨by linarith, by linarith⟩
    have heq : 4 * x1 * x2 - p126 * p126 = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
      simp only [x1, x2, x6, p126, upsX]
      ring
    rwa [heq]
  have hu135 : 0 < 4 * x1 * x3 - p135 * p135 := by
    have := upsX_pos_tri h1 h3 (c := x 4) ⟨by linarith, h5.2⟩
    have heq : 4 * x1 * x3 - p135 * p135 = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by
      simp only [x1, x3, x5, p135, upsX]
      ring
    rwa [heq]
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126; have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hsc : 0 < Real.sqrt cTan := Real.sqrt_pos.mpr (by linarith)
  have hscp1 : 0 < Real.sqrt (1 + cTan) := Real.sqrt_pos.mpr (by linarith)
  have hp126 : 0 < p126 := by simp only [p126]; linarith
  have hp135_hi : p135 ≤ 365 / 100 := by simp only [p135]; linarith
  have hsc_lo : (9 / 10 : ℝ) < Real.sqrt cTan := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    linarith only [hc]
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · by_cases hp : p135 ≤ 0
    · have hL : Real.sqrt (1 + cTan) * (p135 * s126) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hscp1.le (mul_nonpos_of_nonpos_of_nonneg hp hs126.le)
      have hR : 0 < p126 * s135 + 2 * Real.sqrt cTan * (x 0 * x 1) * s135 := by positivity
      linarith only [hL, hR]
    · push Not at hp
      have hs135_gt7 : (7 : ℝ) < s135 := by
        rw [Real.lt_sqrt (by norm_num)]
        have hp2 : p135 * p135 ≤ (365 / 100) * (365 / 100) := mul_self_le_mul_self hp.le hp135_hi
        have h4x : (64 : ℝ) ≤ 4 * x1 * x3 := by
          linarith only [mul_le_mul hx1.1 hx3.1 (by norm_num) (by linarith only [hx1.1])]
        linarith only [hp2, h4x]
      have hs126_le : s126 ≤ 2 * (x 0 * x 1) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have h4 : (2 * (x 0 * x 1)) ^ 2 = 4 * x1 * x2 := by simp only [x1, x2]; ring
        linarith only [h4, sq_nonneg p126]
      have hratio : (365 / 100 : ℝ) * Real.sqrt (1 + cTan) < 7 * Real.sqrt cTan := by
        have hsq : ((365 / 100 : ℝ) * Real.sqrt (1 + cTan)) ^ 2 < (7 * Real.sqrt cTan) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hc]), Real.sq_sqrt (by linarith only
            [hc])]; linarith only [hc]
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have h12 : Real.sqrt (1 + cTan) * (p135 * s126) ≤ ((365 / 100 : ℝ) * Real.sqrt (1 + cTan)) *
        (2 * (x 0 * x 1)) := by
        have hmul := mul_le_mul hp135_hi hs126_le hs126.le (by norm_num)
        have hmul2 := mul_le_mul_of_nonneg_left hmul hscp1.le
        linarith only [hmul2]
      have h23 := mul_lt_mul_of_pos_right hratio (show 0 < 2 * (x 0 * x 1) by positivity)
      have h34 : (7 * Real.sqrt cTan) * (2 * (x 0 * x 1)) < 2 * Real.sqrt cTan * (x 0 * x 1) * s135
        := by
        have := mul_lt_mul_of_pos_left hs135_gt7 (show 0 < 2 * Real.sqrt cTan * (x 0 * x 1) by
          positivity)
        linarith only [this]
      have h45 : 0 < p126 * s135 := by positivity
      linarith only [h12, h23, h34, h45]
  · have hpos1 : 0 < Real.sqrt (1 + cTan) * (p126 * s135) := by positivity
    have hx02 : (4 : ℝ) ≤ x 0 * x 2 := mul_mem_252_252 h1 h3
    have hpos2 : 0 < 2 * Real.sqrt cTan * (x 0 * x 2) - p135 := by
      have : (72 / 10 : ℝ) < 2 * Real.sqrt cTan * (x 0 * x 2) := by
        have hm1 : 4 * (9 / 10 : ℝ) ≤ (x 0 * x 2) * (9 / 10) := mul_le_mul_of_nonneg_right hx02 (by
          norm_num)
        have hm2 : (x 0 * x 2) * (9 / 10) < (x 0 * x 2) * Real.sqrt cTan := mul_lt_mul_of_pos_left
          hsc_lo (by linarith only [hx02])
        linarith only [hm1, hm2]
      linarith only [this, hp135_hi]
    linarith only [hpos1, mul_pos hpos2 hs126]

private theorem taum_at_x4s_eq_scout {cTan cTau y1 y2 y3 y4s y5 y6 : ℝ} (hc : 0 < cTan)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (_hy4s : 0 < y4s)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 *
      y5))
    (hx4s_eq : y4s * y4s = (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) -
      Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 * y5) / (cTan +
        1))) / (2 * (y1 * y1))) :
    taum y1 y2 y3 y4s y5 y6 - cTau = scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4s := y4s * y4s; set x5 := y5 * y5;
    set x6 := y6 * y6
  set u126 := upsX x1 x2 x6; set u135 := upsX x1 x3 x5; set s126 := Real.sqrt u126; set s135 :=
    Real.sqrt u135
  set sc := Real.sqrt cTan; set scp1 := Real.sqrt (1 + cTan); set d4s := Real.sqrt (u126 * u135 /
    (cTan + 1))
  have hx1 : 0 < x1 := mul_pos hy1 hy1; have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135; have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hscp1 : 0 < scp1 := Real.sqrt_pos.mpr (by linarith); have hd4s : 0 < d4s := Real.sqrt_pos.mpr
    (by positivity)
  have h2x1x4s : 2 * x1 * x4s = deltaX4 x1 x2 x3 0 x5 x6 - d4s := by
    rw [hx4s_eq]
    field_simp [ne_of_gt hx1]
  have hd4_at : deltaX4 x1 x2 x3 x4s x5 x6 = d4s := by
    have heq : deltaX4 x1 x2 x3 x4s x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4s := by
      unfold deltaX4
      ring
    linarith [heq]
  have hd4s_sq : d4s ^ 2 = u126 * u135 / (cTan + 1) := Real.sq_sqrt (by positivity)
  have hd4s_split : d4s = s126 * s135 / scp1 := by
    change Real.sqrt (u126 * u135 / (cTan + 1)) = s126 * s135 / scp1
    rw [show u126 * u135 / (cTan + 1) = (s126 * s135 / scp1) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt hu126.le, Real.sq_sqrt hu135.le, Real.sq_sqrt (by
        linarith)]; ring,
      Real.sqrt_sq (by positivity)]
  have h4x1D : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 = cTan * d4s ^ 2 := by
    have hdisc : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 + deltaX4 x1 x2 x3 x4s x5 x6 ^ 2 = u126 * u135
      := by simp only [u126, u135, deltaX, deltaX4, upsX]; ring
    rw [hd4_at] at hdisc
    have hU : u126 * u135 = (cTan + 1) * d4s ^ 2 := by
      rw [hd4s_sq]
      field_simp [show (cTan + 1 : ℝ) ≠ 0 by linarith]
    linarith
  have hs4x1D : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4s x5 x6) = sc * d4s := by
    rw [h4x1D, show cTan * d4s ^ 2 = (sc * d4s) ^ 2 by rw [mul_pow, Real.sq_sqrt hc.le],
      Real.sqrt_sq (by positivity)]
  have hs4_side : ∀ y, 0 < y → Real.sqrt (4 * (y * y) * deltaX x1 x2 x3 x4s x5 x6) = (y / y1) * sc *
    d4s := fun y hy => by
    have hD : deltaX x1 x2 x3 x4s x5 x6 = cTan * d4s ^ 2 / (4 * x1) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [show 4 * (y * y) * deltaX x1 x2 x3 x4s x5 x6 = ((y / y1) * sc * d4s) ^ 2 by
      rw [hD, show x1 = y1 * y1 from rfl]; field_simp [ne_of_gt hy1]; rw [← Real.sq_sqrt hc.le],
        Real.sqrt_sq (by positivity)]
  have hatn2 : ∀ a b : ℝ, 0 < a → atn2 a b = Real.arctan (b / a) := fun a b ha => by
    unfold atn2; by_cases h1 : |b| < a
    · simp [h1]
    · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < b
      · simp only [h2, ↓reduceIte, show a / b = (b / a)⁻¹ by field_simp [ne_of_gt ha, ne_of_gt h2],
        Real.arctan_inv_of_pos (div_pos h2 ha)]; ring
      · simp only [h2, ↓reduceIte]; have hbne : b ≠ 0 := fun h0 => h1 (by subst h0; simpa using ha)
        have h3 : b < 0 := lt_of_le_of_ne (not_lt.mp h2) hbne
        simp only [h3, ↓reduceIte, show a / b = (b / a)⁻¹ by field_simp [ne_of_gt ha, hbne],
          Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h3 ha)]; ring
  have hdih1 : dihY y1 y2 y3 y4s y5 y6 = Real.arctan sc := by
    unfold dihY dihXf
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4s x5 x6)) (-deltaX4 x1 x2 x3
      x4s x5 x6) = _
    have hquot : -d4s / (sc * d4s) = -(sc⁻¹) := by
      field_simp [ne_of_gt hd4s, ne_of_gt hsc]
    rw [hd4_at, hs4x1D, hatn2 _ _ (mul_pos hsc hd4s), hquot,
      Real.arctan_neg, Real.arctan_inv_of_pos hsc]
    ring
  set p126 := x1 + x2 - x6; set p135 := x1 + x3 - x5
  have hd5_fac : -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) = (d4s / s135) * (p126 * s135 - scp1 * (p135
    * s126)) := by
    have hpoly : 2 * x1 * deltaX4 x2 x3 x1 x5 x6 0 + p126 * deltaX4 x1 x2 x3 0 x5 x6 = u126 * p135
      := by simp only [u126, p126, p135, deltaX4, upsX]; ring
    have hsplit : deltaX4 x2 x3 x1 x5 x6 x4s = deltaX4 x2 x3 x1 x5 x6 0 + p126 * x4s := by
      unfold deltaX4
      simp only [p126]
      ring
    rw [hsplit,
        show 2 * x1 * (deltaX4 x2 x3 x1 x5 x6 0 + p126 * x4s) = u126 * p135 - p126 * d4s by
          linear_combination hpoly + p126 * h2x1x4s,
        hd4s_split]
    field_simp [ne_of_gt hs135, ne_of_gt hscp1]; rw [← Real.mul_self_sqrt hu126.le]; ring
  have hd6_fac : -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) = (d4s / s126) * (p135 * s126 - scp1 * (p126
    * s135)) := by
    have hpoly : 2 * x1 * deltaX4 x3 x1 x2 x6 0 x5 + p135 * deltaX4 x1 x2 x3 0 x5 x6 = u135 * p126
      := by simp only [u135, p126, p135, deltaX4, upsX]; ring
    have hsplit : deltaX4 x3 x1 x2 x6 x4s x5 = deltaX4 x3 x1 x2 x6 0 x5 + p135 * x4s := by
      unfold deltaX4
      simp only [p135]
      ring
    rw [hsplit,
        show 2 * x1 * (deltaX4 x3 x1 x2 x6 0 x5 + p135 * x4s) = u135 * p126 - p135 * d4s by
          linear_combination hpoly + p135 * h2x1x4s,
        hd4s_split]
    field_simp [ne_of_gt hs126, ne_of_gt hscp1]; rw [← Real.mul_self_sqrt hu135.le]; ring
  have hdih2 : dihY y2 y3 y1 y5 y6 y4s = Real.pi / 2 - Real.arctan ((scp1 * (p135 * s126) - p126 *
    s135) / ((2 * sc) * (y1 * y2) * s135)) := by
    unfold dihY dihXf
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4s)) (-deltaX4 x2 x3 x1 x5
      x6 x4s) = _
    rw [show deltaX x2 x3 x1 x5 x6 x4s = deltaX x1 x2 x3 x4s x5 x6 by unfold deltaX; ring, hs4_side
      y2 hy2, hatn2 _ _ (by positivity),
        show -deltaX4 x2 x3 x1 x5 x6 x4s = -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) / (2 * x1) by
          field_simp [ne_of_gt hx1], hd5_fac,
        show x1 = y1 * y1 from rfl,
        show (d4s / s135 * (p126 * s135 - scp1 * (p135 * s126)) / (2 * (y1 * y1))) / (y2 / y1 * sc *
          d4s) =
          -((scp1 * (p135 * s126) - p126 * s135) / (2 * sc * (y1 * y2) * s135)) by
          field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hsc, ne_of_gt hd4s, ne_of_gt hs135];
            ring, Real.arctan_neg]; ring
  have hdih3 : dihY y3 y1 y2 y6 y4s y5 = Real.pi / 2 - Real.arctan ((scp1 * (p126 * s135) - p135 *
    s126) / ((2 * sc) * (y1 * y3) * s126)) := by
    unfold dihY dihXf
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x3 * deltaX x3 x1 x2 x6 x4s x5)) (-deltaX4 x3 x1 x2 x6
      x4s x5) = _
    rw [show deltaX x3 x1 x2 x6 x4s x5 = deltaX x1 x2 x3 x4s x5 x6 by unfold deltaX; ring, hs4_side
      y3 hy3, hatn2 _ _ (by positivity),
        show -deltaX4 x3 x1 x2 x6 x4s x5 = -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) / (2 * x1) by
          field_simp [ne_of_gt hx1], hd6_fac,
        show x1 = y1 * y1 from rfl,
        show (d4s / s126 * (p135 * s126 - scp1 * (p126 * s135)) / (2 * (y1 * y1))) / (y3 / y1 * sc *
          d4s) =
          -((scp1 * (p126 * s135) - p135 * s126) / (2 * sc * (y1 * y3) * s126)) by
          field_simp [ne_of_gt hy1, ne_of_gt hy3, ne_of_gt hsc, ne_of_gt hd4s, ne_of_gt hs126];
            ring, Real.arctan_neg]; ring
  rw [taum_eq_rhoDih, hdih1, hdih2, hdih3]; unfold scoutTaumVal; dsimp only [vec6, sc, scp1, s126,
    s135, p126, p135]
  rw [← show 4 * x1 * x2 - p126 * p126 = u126 by simp only [u126, p126, upsX]; ring,
      ← show 4 * x1 * x3 - p135 * p135 = u135 by simp only [u135, p135, upsX]; ring]

/-! ## 3. Shared `d(taum)/dy4 > 0` & `LP829Family` 5-Whale Closer -/

private theorem shared_d4Ext_pos :
    ∀ x, (tBox Shards.box_W5b_SharedD4_d4Ext).mem x → 0 < cleanDerivTarget 0 false 0 x := fun x hx
      => by
  have hp := checkSimTreeW5b_1_sound (.ext (.cleanDeriv 0 false ⟨0, 0⟩)) _
    Shards.box_W5b_SharedD4_d4Ext
    (specW5b_ext (specExt_cleanDeriv 0 false ⟨0, 0⟩ _)) _ Shards.cert_W5b_SharedD4_d4Ext x hx
  simpa [V2Sound.qrToQ] using hp

private theorem close_lp829_core {cTan cTau : ℝ} (hc833 : 833 / 1000 ≤ cTan)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 /
      25)
    (hbranch : cTan * delta4SquaredY y1 y2 y3 y4 y5 y6 ≤ 4 * x1DeltaY y1 y2 y3 y4 y5 y6)
    (hx4lb : 0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 y5 y6))
    (hdisj : 0 < x4StarGtVal (1 / (1 + cTan)) (3969 / 625) (vec6 y1 y2 y3 2 y5 y6) ∨
      (0 < deltaXY (vec6 y1 y2 y3 2 y5 y6) ∧ 0 < taum y1 y2 y3 2 y5 y6 - cTau) ∨
      0 < scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6)) :
    taum y1 y2 y3 y4 y5 y6 > cTau := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := y4 * y4; set x5 := y5 * y5; set
    x6 := y6 * y6
  have hx1b := sq_mem_252 hb1; have hx2b := sq_mem_252 hb2; have hx3b := sq_mem_252 hb3
  have hx4b := sq_mem_252 hb4; have hx5b := sq_mem_39 hb5; have hx6b := sq_mem_252 hb6
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_tri hb1 hb2 ⟨by linarith, by linarith⟩
  have hu135 : 0 < upsX x1 x3 x5 := upsX_pos_tri hb1 hb3 ⟨by linarith, hb5.2⟩
  set U := upsX x1 x2 x6 * upsX x1 x3 x5; set d4s := Real.sqrt (U / (cTan + 1))
  set x4s := (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)
  have hU : 0 < U := mul_pos hu126 hu135; have hd4s : 0 < d4s := Real.sqrt_pos.mpr (by positivity)
  have hd4s_sq : d4s ^ 2 = U / (cTan + 1) := Real.sq_sqrt (by positivity)
  have hd4_x4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6 := deltaX4_pos_829 hx1b hx2b hx3b ⟨by linarith,
    hx4b.2⟩ hx5b hx6b
  have hdisc_x4 : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 = U := by
    simp only [U, deltaX, deltaX4, upsX]
    ring
  have hbranch' : cTan * deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
    unfold x1DeltaY delta4SquaredY yOfX x1DeltaX delta4SquaredX at hbranch
    simpa only [x1, x2, x3, x4, x5, x6, pow_two, mul_assoc] using hbranch
  have hx4s_le_x4 : x4s ≤ x4 := by
    have hle_sq : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ d4s ^ 2 := by
      rw [hd4s_sq, le_div_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right hc833 (sq_nonneg (deltaX4 x1 x2 x3 x4 x5 x6))
      linarith
    have hd4le : deltaX4 x1 x2 x3 x4 x5 x6 ≤ d4s := le_of_sq_le_sq hle_sq hd4s.le
    rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl, div_le_iff₀ (by
      positivity)]
    have heq : deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4 := by
      unfold deltaX4
      ring
    linarith [heq]
  have hx4_delta_pos : 0 < deltaX x1 x2 x3 x4 x5 x6 := by
    have h1' : 0 < cTan * deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := mul_pos (by linarith) (sq_pos_of_pos
      hd4_x4)
    exact pos_of_mul_pos_right (by linarith) (by positivity : (0 : ℝ) ≤ 4 * x1)
  have hgt_of_x4StarGt : ∀ lb : ℝ,
      0 < x4StarGtVal (1 / (1 + cTan)) lb (vec6 y1 y2 y3 2 y5 y6) → lb < x4s := by
    intro lb hgt
    unfold x4StarGtVal at hgt
    simp only [vec6] at hgt
    have hu1 : 4 * (y1 * y1) * (y2 * y2) - (y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y2 * y2 - y6 *
      y6) = upsX x1 x2 x6 := by simp only [x1, x2, x6, upsX]; ring
    have hu2 : 4 * (y1 * y1) * (y3 * y3) - (y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y3 * y3 - y5 *
      y5) = upsX x1 x3 x5 := by simp only [x1, x3, x5, upsX]; ring
    have hlin : 2 * (y1 * y1) * (y2 * y2 + y3 * y3 - lb) - (y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1
      + y3 * y3 - y5 * y5) = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * lb := by
      simp only [x1, x2, x3, x5, x6, deltaX4]
      ring
    have hsq : Real.sqrt (upsX x1 x2 x6) * Real.sqrt (upsX x1 x3 x5) * Real.sqrt (1 / (1 + cTan)) =
      d4s := by
      rw [← Real.sqrt_mul hu126.le, ← Real.sqrt_mul (mul_nonneg hu126.le hu135.le)]
      congr 1
      ring
    rw [hu1, hu2, hlin, hsq] at hgt
    rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl, lt_div_iff₀ (by
      positivity)]; linarith
  have hderiv_ext : ∀ c, 71 / 50 ≤ c → c ≤ 63 / 25 → 0 < cleanDerivTarget 0 false 0 (vec6 y1 y2 y3 c
    y5 y6) := fun c hc1 hc2 =>
    shared_d4Ext_pos _ <| mem_tBox_vec6
      (by simp only [Shards.box_W5b_SharedD4_d4Ext, vec6, qr2_val, qr252_val]; exact hb1)
      (by simp only [Shards.box_W5b_SharedD4_d4Ext, vec6, qr2_val, qr252_val]; exact hb2)
      (by simp only [Shards.box_W5b_SharedD4_d4Ext, vec6, qr2_val, qr252_val]; exact hb3)
      (by simp only [Shards.box_W5b_SharedD4_d4Ext, vec6, qrToQ_def]; norm_num; exact ⟨hc1, hc2⟩)
      (by simp only [Shards.box_W5b_SharedD4_d4Ext, vec6, qr301_val, qr39_val]; exact hb5)
      (by simp only [Shards.box_W5b_SharedD4_d4Ext, vec6, qr2_val, qr252_val]; exact hb6)
  rcases hdisj with hgtMax | ⟨hd2, htaum2⟩ | hscout
  · linarith [hgt_of_x4StarGt (3969 / 625) hgtMax, hx4b.2]
  · have hmono := taumCombo_monoOn_y4 0 y1 y2 y3 2 y4 y5 y6 hy1 hy2 hy3 (by norm_num) hb4.1
      (fun c hc => ⟨deltaX_concave_seg (a := 4) (b := x4) (t := c * c) hx1 (le_trans (by norm_num)
        (mul_self_le_mul_self (by norm_num) hc.1))
        (mul_self_le_mul_self (by linarith [hc.1]) hc.2)
        (by unfold deltaXY at hd2; simp only [vec6] at hd2; simpa only [x1, x2, x3, x5, x6, show (2
          : ℝ) * 2 = 4 by norm_num] using hd2)
        hx4_delta_pos, upsX_pos_tri hb2 hb3 ⟨by linarith [hc.1], by linarith [hc.2, hb4.2]⟩⟩)
      (fun c hc => by simpa [cleanDerivTarget, vec6] using hderiv_ext c (by linarith [hc.1]) (by
        linarith [hc.2, hb4.2]))
    have hle := hmono ⟨le_rfl, hb4.1⟩ ⟨hb4.1, le_rfl⟩ hb4.1; simp only [zero_mul, add_zero] at hle;
      linarith
  · have hx4s_gt := hgt_of_x4StarGt (5041 / 2500) hx4lb
    set y4s := Real.sqrt x4s
    have hy4s_lo : 71 / 50 < y4s := by rw [Real.lt_sqrt (by norm_num)]; norm_num; exact hx4s_gt
    have hy4s_le : y4s ≤ y4 := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by linarith
      [hx4s_le_x4, show x4 = y4 * y4 from rfl]⟩
    have hy4s_sq : y4s * y4s = x4s := Real.mul_self_sqrt (by linarith)
    have hmono := taumCombo_monoOn_y4 0 y1 y2 y3 y4s y4 y5 y6 hy1 hy2 hy3 (by linarith) hy4s_le
      (fun c hc => by
        have hc_box : 71 / 50 ≤ c ∧ c ≤ 63 / 25 := ⟨by linarith [hc.1], by linarith [hc.2, hb4.2]⟩
        have hcc_ge : x4s ≤ c * c := by
          rw [← hy4s_sq]
          exact mul_self_le_mul_self (by linarith) hc.1
        have hcc_b : 2 ≤ c * c ∧ c * c ≤ 3969 / 625 :=
          sq_mem_bounds (by norm_num) hc_box.1 hc_box.2 (by norm_num) (by norm_num)
        have hd4_c_pos : 0 < deltaX4 x1 x2 x3 (c * c) x5 x6 :=
          deltaX4_pos_829 hx1b hx2b hx3b hcc_b hx5b hx6b
        have hd4_c_le : deltaX4 x1 x2 x3 (c * c) x5 x6 ≤ d4s := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x1)).mp hcc_ge
          linarith [show deltaX4 x1 x2 x3 (c * c) x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * (c *
            c) by unfold deltaX4; ring]
        have hdisc_c : 4 * x1 * deltaX x1 x2 x3 (c * c) x5 x6 + deltaX4 x1 x2 x3 (c * c) x5 x6 ^ 2 =
          U := by simp only [U, deltaX, deltaX4, upsX]; ring
        have hU_gt : d4s ^ 2 < U := by
          rw [hd4s_sq, div_lt_iff₀ (by linarith)]
          have : U * 1 < U * (cTan + 1) := mul_lt_mul_of_pos_left (by linarith) hU
          linarith
        have hd4_sq_le : deltaX4 x1 x2 x3 (c * c) x5 x6 ^ 2 ≤ d4s ^ 2 := by
          rw [pow_two, pow_two]; exact mul_self_le_mul_self hd4_c_pos.le hd4_c_le
        have hmul_pos : 0 < 4 * x1 * deltaX x1 x2 x3 (c * c) x5 x6 := by linarith [hdisc_c, hU_gt,
          hd4_sq_le]
        exact ⟨by unfold deltaY; exact pos_of_mul_pos_right hmul_pos (by positivity : (0 : ℝ) ≤ 4 *
          x1),
               upsX_pos_tri hb2 hb3 ⟨hc_box.1, by linarith [hc_box.2]⟩⟩)
      (fun c hc => by simpa [cleanDerivTarget, vec6] using hderiv_ext c (by linarith [hc.1]) (by
        linarith [hc.2, hb4.2]))
    have hle := hmono ⟨le_rfl, hy4s_le⟩ ⟨hy4s_le, le_rfl⟩ hy4s_le
    simp only [zero_mul, add_zero] at hle
    linarith [taum_at_x4s_eq_scout (cTau := cTau) (by linarith) hy1 hy2 hy3 (by linarith) hu126
      hu135 hy4s_sq]

private theorem scout_w5b_spec (cTan cTau : OxI.QR) (cTanR cTauR : ℝ) (root : CBox6)
    (h1 : (qrToQ cTan : ℝ) = cTanR) (h2 : (qrToQ cTau : ℝ) = cTauR) (hcPos : 0 < cTanR)
    (hbox : ∀ x, (tBox root).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x
      2 ∧ x 2 ≤ 63 / 25) ∧
      (301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25)) :
    W5bSpecSound (.scoutTaum cTan cTau) root (scoutTaumVal cTanR cTauR) := by
  have hu126_of : ∀ x, (tBox root).mem x →
      0 < 4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x
        1 - x 5 * x 5) := fun x hx => by
    have ⟨a, b', _, _, e⟩ := hbox x hx
    have := upsX_pos_tri (c := x 5) a b' ⟨by linarith [e.1], by linarith [e.2]⟩
    linarith [show 4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0
      + x 1 * x 1 - x 5 * x 5) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) by unfold upsX; ring]
  have hu135_of : ∀ x, (tBox root).mem x →
      0 < 4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x
        2 - x 4 * x 4) := fun x hx => by
    have ⟨a, _, c, d, _⟩ := hbox x hx
    have := upsX_pos_tri (c := x 4) a c ⟨by linarith [d.1], d.2⟩
    linarith [show 4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0
      + x 2 * x 2 - x 4 * x 4) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) by unfold upsX; ring]
  have h1' : (V2Sound.qrToQ cTan : ℝ) = cTanR := (v2_qrToQ_eq cTan).trans h1
  have h2' : (V2Sound.qrToQ cTau : ℝ) = cTauR := (v2_qrToQ_eq cTau).trans h2
  rw [← h1', ← h2']
  refine specW5b_scoutTaum cTan cTau root (by linarith only [h1', hcPos])
    (fun x hx => let ⟨a, b', c, _, _⟩ := hbox x hx; ⟨by linarith only [a.1], by linarith only
      [b'.1], by linarith only [c.1]⟩)
    hu126_of hu135_of
    (fun x hx => by
      have ⟨a, _, c, _, _⟩ := hbox x hx
      have hc126 : Continuous (fun y : Fin 6 → ℝ =>
          4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0 * y 0 + y 1 * y
            1 - y 5 * y 5)) := by fun_prop
      have hopen : IsOpen {y : Fin 6 → ℝ | 0 < y 0 ∧ 0 < y 2 ∧
          0 < 4 * (y 0 * y 0) * (y 1 * y 1) - (y 0 * y 0 + y 1 * y 1 - y 5 * y 5) * (y 0 * y 0 + y 1
            * y 1 - y 5 * y 5)} :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          ((isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt continuous_const
            hc126))
      exact hopen.mem_nhds ⟨by linarith, by linarith, hu126_of x hx⟩)
    (fun x hx => by
      have ⟨a, b', _, _, _⟩ := hbox x hx
      have hc135 : Continuous (fun y : Fin 6 → ℝ =>
          4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0 * y 0 + y 2 * y
            2 - y 4 * y 4)) := by fun_prop
      have hopen : IsOpen {y : Fin 6 → ℝ | 0 < y 0 ∧ 0 < y 1 ∧
          0 < 4 * (y 0 * y 0) * (y 2 * y 2) - (y 0 * y 0 + y 2 * y 2 - y 4 * y 4) * (y 0 * y 0 + y 2
            * y 2 - y 4 * y 4)} :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          ((isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt continuous_const
            hc135))
      exact hopen.mem_nhds ⟨by linarith, by linarith, hu135_of x hx⟩)

private theorem mem_b829_box {y1 y2 y3 y5 y6 : ℝ} {hi5 hi6 : OxI.QR}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ (qrToQ hi5 : ℝ)) (hb6 : 2 ≤ y6 ∧ y6 ≤ (qrToQ hi6 : ℝ))
    {box : CBox6} (hbox : box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩, vec6 ⟨63, 24⟩
      ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩ hi5 hi6⟩) :
    (tBox box).mem (vec6 y1 y2 y3 2 y5 y6) := by
  subst hbox; intro i; match i with
  | 0 => simp only [tBox, vec6, qr2_val, qr252_val]; exact hb1
  | 1 => simp only [tBox, vec6, qr2_val, qr252_val]; exact hb2
  | 2 => simp only [tBox, vec6, qr2_val, qr252_val]; exact hb3
  | 3 => simp only [tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
  | 4 => simp only [tBox, vec6, qr301_val]; exact hb5
  | 5 => simp only [tBox, vec6, qr2_val]; exact hb6

private theorem b829_box_bounds {hi5 hi6 : OxI.QR} {box : CBox6}
    (h5hi : (qrToQ hi5 : ℝ) ≤ 39 / 10) (h6hi : (qrToQ hi6 : ℝ) ≤ 63 / 25)
    (hbox : box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩, vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63,
      24⟩ ⟨2, 0⟩ hi5 hi6⟩) :
    ∀ x, (tBox box).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤
      63 / 25) ∧
      (301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
  subst hbox; intro x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h4 := hx 4; have h5 := hx 5
  simp only [tBox, vec6, qr2_val, qr252_val, qr301_val] at h0 h1 h2 h4 h5
  exact ⟨h0, h1, h2, ⟨h4.1, le_trans h4.2 h5hi⟩, ⟨h5.1, le_trans h5.2 h6hi⟩⟩

private theorem lp829_shared_x4lb {cTan y1 y2 y3 y5 y6 : ℝ} (hc : 833 / 1000 ≤ cTan)
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 y5 y6) := by
  have hpos := checkSimTreeW5b_1_sound (.x4StarGt ⟨1000, 1832⟩ ⟨5041, 2499⟩) _ _
    (specW5b_x4StarGt ⟨1000, 1832⟩ ⟨5041, 2499⟩ _) _ Shards.cert_W5b_8293089898_x4StarLb (vec6 y1 y2
      y3 2 y5 y6)
    (mem_b829_box hb1 hb2 hb3 ⟨hb5.1, by rw [qr39_val]; exact hb5.2⟩ ⟨hb6.1, by
      rw [qr252_val]
      exact hb6.2⟩ rfl)
  have h1 : (V2Sound.qrToQ (⟨1000, 1832⟩ : OxI.QR) : ℝ) = 1 / (1 + 833 / 1000) := by
    rw [v2_qrToQ_eq]
    norm_num [qrToQ_def]
  have h2 : (V2Sound.qrToQ (⟨5041, 2499⟩ : OxI.QR) : ℝ) = 5041 / 2500 := by
    rw [v2_qrToQ_eq]
    norm_num [qrToQ_def]
  rw [h1, h2] at hpos
  exact x4StarGtVal_mono_cTan (by norm_num) hc hpos

private theorem close_lp829_scout3d {cTanQ cTauQ : OxI.QR} {cTan cTau : ℝ}
    {box : CBox6} {tree : SimTreeL2Plus}
    (hc1 : (qrToQ cTanQ : ℝ) = cTan) (hc2 : (qrToQ cTauQ : ℝ) = cTau) (hc833 : 833 / 1000 ≤ cTan)
    (hbox : box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩, vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63,
      24⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩⟩)
    (hcert : checkSimTreeW5b [.scoutTaum cTanQ cTauQ] none [] box tree = true)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2 * h0) (h2 : 2 ≤ y2 ∧ y2 ≤ 2 * h0) (h3 : 2 ≤ y3 ∧ y3 ≤ 2 * h0)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 2 * h0) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) (h6 : 2 ≤ y6 ∧ y6 ≤ 2 * h0) :
    4 * x1DeltaY y1 y2 y3 y4 y5 y6 < cTan * delta4SquaredY y1 y2 y3 y4 y5 y6 ∨ taum y1 y2 y3 y4 y5
      y6 > cTau := by
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith only [h1.2, h2h0_val]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith only [h2.2, h2h0_val]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith only [h3.2, h2h0_val]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith only [h4.2, h2h0_val]⟩
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith only [h6.2, h2h0_val]⟩
  by_cases hlt : 4 * x1DeltaY y1 y2 y3 y4 y5 y6 < cTan * delta4SquaredY y1 y2 y3 y4 y5 y6
  · exact Or.inl hlt
  · right; push Not at hlt
    have hscout3 : 0 < scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 (301 / 100) 2) :=
      checkSimTreeW5b_1_sound (.scoutTaum cTanQ cTauQ) _ box
        (scout_w5b_spec cTanQ cTauQ cTan cTau box hc1 hc2 (by linarith only [hc833])
          (b829_box_bounds (by rw [qr301_val]; norm_num) (by rw [qr2_val]; norm_num) hbox))
        tree hcert (vec6 y1 y2 y3 2 (301 / 100) 2)
        (mem_b829_box hb1 hb2 hb3 ⟨le_rfl, by rw [qr301_val]⟩ ⟨le_rfl, by rw [qr2_val]⟩ hbox)
    have hscout := lt_of_lt_of_le hscout3 (scoutTaumVal_ge_3d (by linarith) hb1 hb2 hb3 h5 hb6
      fun t5 t6 ht5 ht6 => lp829_shared_x4lb hc833 hb1 hb2 hb3 ht5 ht6)
    exact close_lp829_core hc833 hb1 hb2 hb3 hb4 h5 hb6 hlt (lp829_shared_x4lb hc833 hb1 hb2 hb3 h5
      hb6) (Or.inr (Or.inr hscout))

/-! ## 4. Wave W5b Theorems 1–5 (`LP829Family`) -/

theorem lpStmt_8293089898 : Kepler.Assembly.lpIneqStatement_099 := fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  => by
  rcases close_lp829_scout3d (cTanQ := ⟨833, 999⟩) (cTauQ := ⟨-13, 499⟩) (cTan := 833 / 1000) (cTau
    := -13 / 500)
    (by norm_num [qrToQ_def]) (by norm_num [qrToQ_def]) le_rfl rfl
      Shards.cert_W5b_8293089898_scout3d
    h1 h2 h3 h4 (by norm_num at h5 ⊢; exact h5) h6 with h | h
  · left; norm_num at h ⊢; exact h
  · right; norm_num at h ⊢; linarith

theorem nliLp_8293089898 : Kepler.Assembly.lpIneqProp "8293089898" := by
  unfold Kepler.Assembly.lpIneqProp; simp only [show "8293089898" ∈ Kepler.Assembly.lpIneqIds by
    decide, ↓reduceIte]; exact lpStmt_8293089898

theorem lpStmt_2513405547 : Kepler.Assembly.lpIneqStatement_100 := fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  => by
  rcases close_lp829_scout3d (cTanQ := ⟨34079, 4999⟩) (cTauQ := ⟨79, 249⟩) (cTan := 34079 / 5000)
    (cTau := 79 / 250)
    (by norm_num [qrToQ_def]) (by norm_num [qrToQ_def]) (by norm_num) rfl
      Shards.cert_W5b_2513405547_scout3d
    h1 h2 h3 h4 (by norm_num at h5 ⊢; exact h5) h6 with h | h
  · left; norm_num at h ⊢; exact h
  · right; norm_num at h ⊢; linarith

theorem nliLp_2513405547 : Kepler.Assembly.lpIneqProp "2513405547" := by
  unfold Kepler.Assembly.lpIneqProp; simp only [show "2513405547" ∈ Kepler.Assembly.lpIneqIds by
    decide, ↓reduceIte]; exact lpStmt_2513405547

private theorem lp6404_y42_euler_spec :
    W5bSpecSound (.ext (.eulerTaum ⟨0, 0⟩ ⟨-31, 199⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0,
      0⟩)))
      Shards.box_W5b_6404645741_y42_4d
      (fun x => if 0 < deltaXY x then eulerTaumTarget 0 (-31 / 200) (fun _ => 0) x else 0) := by
  have hspec := specExt_eulerTaum_ite ⟨0, 0⟩ ⟨-31, 199⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0,
    0⟩)
    Shards.box_W5b_6404645741_y42_4d
    (fun x hx => by
      have ⟨hx1, hx2, hx3, _, _⟩ := b829_box_bounds (by rw [qr39_val]) (by rw [qr2_val]; norm_num)
        rfl x hx
      exact ⟨by linarith only [hx1.1], by linarith only [hx2.1], by linarith only [hx3.1]⟩)
    (fun x hx => by
      have ⟨hx1, hx2, _, _, hx6⟩ := b829_box_bounds (by rw [qr39_val]) (by rw [qr2_val]; norm_num)
        rfl x hx
      exact upsX_pos_tri hx1 hx2 ⟨by linarith only [hx6.1], by linarith only [hx6.2]⟩)
    (fun x hx => by
      have ⟨_, hx2, hx3, _, _⟩ := b829_box_bounds (by rw [qr39_val]) (by rw [qr2_val]; norm_num) rfl
        x hx
      have hx4 : x 3 = 2 := by
        have h3' := hx 3; simp only [tBox, Shards.box_W5b_6404645741_y42_4d, vec6, qr2_val] at h3';
          exact le_antisymm h3'.2 h3'.1
      rw [hx4]; exact upsX_pos_tri hx2 hx3 ⟨by norm_num, by norm_num⟩)
    (fun x hx => by
      have ⟨hx1, _, hx3, hx5, _⟩ := b829_box_bounds (by rw [qr39_val]) (by rw [qr2_val]; norm_num)
        rfl x hx
      exact upsX_pos_tri hx1 hx3 ⟨by linarith only [hx5.1], hx5.2⟩)
    (fun x hx => by
      have ⟨hx1, hx2, hx3, hx5, hx6⟩ :=
        b829_box_bounds (by rw [qr39_val]) (by rw [qr2_val]; norm_num) rfl x hx
      have hx4 : x 3 = 2 := by
        have h3' := hx 3; simp only [tBox, Shards.box_W5b_6404645741_y42_4d, vec6, qr2_val] at h3';
          exact le_antisymm h3'.2 h3'.1
      unfold twoEulerAY; rw [hx4]
      have s1 := sq_mem_252 hx1; have s2 := sq_mem_252 hx2; have s3 := sq_mem_252 hx3
      have s5 := sq_mem_39 hx5; have s6 := sq_mem_252 hx6
      have hp12 : 4 ≤ x 0 * x 1 := mul_mem_252_252 hx1 hx2
      have hp123 : 8 ≤ x 0 * x 1 * x 2 := le_trans (by norm_num) (mul_le_mul hp12 hx3.1 (by
        norm_num) (by linarith only [hp12]))
      have hm1 : 4 * x 0 ≤ x 0 * (x 1 * x 1 + x 2 * x 2 - 2 * 2) := by
        have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ x 1 * x 1 + x 2 * x 2 - 2 * 2 by linarith
          only [s2.1, s3.1]) (by linarith only [hx1.1] : (0 : ℝ) ≤ x 0)
        linarith only [this]
      have hm2 : -(721 / 100) * x 1 ≤ x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) := by
        have := mul_le_mul_of_nonneg_left (show -(721 / 100 : ℝ) ≤ x 0 * x 0 + x 2 * x 2 - x 4 * x 4
          by linarith only [s1.1, s3.1, s5.2]) (by linarith only [hx2.1] : (0 : ℝ) ≤ x 1)
        linarith only [this]
      have hm3 : (164 / 100) * x 2 ≤ x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) := by
        have := mul_le_mul_of_nonneg_left (show (164 / 100 : ℝ) ≤ x 0 * x 0 + x 1 * x 1 - x 5 * x 5
          by linarith only [s1.1, s2.1, s6.2]) (by linarith only [hx3.1] : (0 : ℝ) ≤ x 2)
        linarith only [this]
      linarith only [hp123, hm1, hm2, hm3, hx1.1, hx2.2, hx3.1])
  have hfeq : (fun x => if 0 < deltaXY x then
        eulerTaumTarget (V2Sound.qrToQ (⟨0, 0⟩ : OxI.QR) : ℝ) (V2Sound.qrToQ (⟨-31, 199⟩ : OxI.QR) :
          ℝ)
          (fun i => (V2Sound.qrToQ (vec6 (⟨0, 0⟩ : OxI.QR) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ i) :
            ℝ)) x else 0) =
      (fun x => if 0 < deltaXY x then eulerTaumTarget 0 (-31 / 200) (fun _ => 0) x else 0) := by
    funext x; by_cases hd : 0 < deltaXY x
    · simp only [hd, ↓reduceIte]; unfold eulerTaumTarget
      rw [v2_qrToQ_eq, qr0_val, v2_qrToQ_eq, show (qrToQ (⟨-31, 199⟩ : OxI.QR) : ℝ) = -31 / 200 by
        norm_num [qrToQ_def]]
      have hsum : (∑ i : Fin 6, x i * (V2Sound.qrToQ (vec6 (⟨0, 0⟩ : OxI.QR) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
        ⟨0, 0⟩ ⟨0, 0⟩ i) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [v2_qrToQ_eq]
          fin_cases i <;> simp only [vec6, qr0_val, mul_zero]
      rw [hsum, zero_mul, add_zero]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
    · simp only [hd, ↓reduceIte]
  have hspec' : ExtSpecSound (.eulerTaum ⟨0, 0⟩ ⟨-31, 199⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    ⟨0, 0⟩))
      Shards.box_W5b_6404645741_y42_4d
      (fun x => if 0 < deltaXY x then eulerTaumTarget 0 (-31 / 200) (fun _ => 0) x else 0) := by
    rwa [← hfeq]
  exact specW5b_ext hspec'

private theorem lp6404_d6y42_spec :
    W5bSpecSound (.ext (.cleanDeriv 2 false ⟨0, 0⟩)) Shards.box_W5b_6404645741_d6y42
      (cleanDerivTarget 2 false 0) := by
  have hspec := specExt_cleanDeriv 2 false ⟨0, 0⟩ Shards.box_W5b_6404645741_d6y42
  rw [v2_qrToQ_eq, qr0_val] at hspec; exact specW5b_ext hspec

theorem lpStmt_6404645741 : Kepler.Assembly.lpIneqStatement_101 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hlt : 4 * x1DeltaY y1 y2 y3 y4 y5 y6 < (1.914 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6
  · exact Or.inl hlt
  · right; push Not at hlt
    have hscout3d : 0 < -x4StarGtVal (1 / (1 + 957 / 500)) 4 (vec6 y1 y2 y3 2 (301 / 100) 2) ∨
        0 < scoutTaumVal (957 / 500) (31 / 200) (vec6 y1 y2 y3 2 (301 / 100) 2) := by
      have h := checkSimTreeW5b_2_sound
        (.x4StarLt ⟨500, 1456⟩ ⟨4, 0⟩) (.scoutTaum ⟨957, 499⟩ ⟨31, 199⟩) _ _ _
        (specW5b_x4StarLt ⟨500, 1456⟩ ⟨4, 0⟩ _)
        (scout_w5b_spec ⟨957, 499⟩ ⟨31, 199⟩ (957 / 500) (31 / 200) _ (by norm_num [qrToQ_def]) (by
          norm_num [qrToQ_def]) (by norm_num)
          (b829_box_bounds (by rw [qr301_val]; norm_num) (by rw [qr2_val]; norm_num) rfl))
        _ Shards.cert_W5b_6404645741_scout3d (vec6 y1 y2 y3 2 (301 / 100) 2)
        (mem_b829_box hb1 hb2 hb3 ⟨le_rfl, by rw [qr301_val]⟩ ⟨le_rfl, by rw [qr2_val]⟩ rfl)
      have hc1 : (V2Sound.qrToQ (⟨500, 1456⟩ : OxI.QR) : ℝ) = 1 / (1 + 957 / 500) := by
        rw [v2_qrToQ_eq]
        norm_num [qrToQ_def]
      have hc2 : (V2Sound.qrToQ (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by
        rw [v2_qrToQ_eq]
        norm_num [qrToQ_def]
      rwa [hc1, hc2] at h
    have hy42_4d : ∀ t5, (301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10) →
        0 < x4StarGtVal (1 / (1 + 957 / 500)) 4 (vec6 y1 y2 y3 2 t5 2) ∨
        (0 < deltaXY (vec6 y1 y2 y3 2 t5 2) ∧ 0 < taum y1 y2 y3 2 t5 2 - 31 / 200) := by
      intro t5 ht5
      rcases checkSimTreeW5b_2_sound
        (.x4StarGt ⟨500, 1456⟩ ⟨4, 0⟩)
        (.ext (.eulerTaum ⟨0, 0⟩ ⟨-31, 199⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩))) _ _ _
        (specW5b_x4StarGt ⟨500, 1456⟩ ⟨4, 0⟩ _)
        lp6404_y42_euler_spec
        _ Shards.cert_W5b_6404645741_y42_4d (vec6 y1 y2 y3 2 t5 2)
        (mem_b829_box hb1 hb2 hb3 ⟨ht5.1, by rw [qr39_val]; exact ht5.2⟩
          ⟨le_rfl, by rw [qr2_val]⟩ rfl) with h | h
      · have hc1 : (V2Sound.qrToQ (⟨500, 1456⟩ : OxI.QR) : ℝ) = 1 / (1 + 957 / 500) := by
          rw [v2_qrToQ_eq]
          norm_num [qrToQ_def]
        have hc2 : (V2Sound.qrToQ (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by
          rw [v2_qrToQ_eq]
          norm_num [qrToQ_def]
        rw [hc1, hc2] at h; exact Or.inl h
      · right; by_cases hd : 0 < deltaXY (vec6 y1 y2 y3 2 t5 2)
        · simp only [hd, ↓reduceIte, eulerTaumTarget, vec6, zero_mul, add_zero, mul_zero,
          Finset.sum_const_zero] at h
          exact ⟨hd, by linarith only [h]⟩
        · simp only [hd, ↓reduceIte] at h; exact absurd h (lt_irrefl 0)
    have hd6y42 : ∀ t6, (2 ≤ t6 ∧ t6 ≤ 63 / 25) → 0 < cleanDerivTarget 2 false 0 (vec6 y1 y2 y3 2 y5
      t6) := fun t6 ht6 =>
      checkSimTreeW5b_1_sound (.ext (.cleanDeriv 2 false ⟨0, 0⟩)) _ _ lp6404_d6y42_spec
        _ Shards.cert_W5b_6404645741_d6y42 (vec6 y1 y2 y3 2 y5 t6)
        (mem_b829_box hb1 hb2 hb3
          ⟨hb5.1, by rw [qr39_val]; exact hb5.2⟩
          ⟨ht6.1, by rw [qr252_val]; exact ht6.2⟩ rfl)
    have hdisj_2 := lp6404_ivt_disj (cTan := 957 / 500) (cTau := 31 / 200) (by norm_num) hb1 hb2 hb3
      hb5 hb6
      (fun {t5 t6} ht5 ht6 hzero => taum_at_x4s_eq_scout (by norm_num) (by linarith) (by linarith)
        (by linarith) (by norm_num)
        (upsX_pos_tri hb1 hb2 ⟨by linarith, by linarith⟩) (upsX_pos_tri hb1 hb3 ⟨by linarith,
          ht5.2⟩)
        (eq_x4s_of_x4StarGt_eq_zero (by norm_num) hb1 hb2 hb3 ht5 ht6 hzero))
      (fun t5 t6 ht5 ht6 => lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 ht5 ht6) hscout3d hy42_4d
        hd6y42
    have hres := close_lp829_core (cTan := 957 / 500) (cTau := 31 / 200) (by norm_num) hb1 hb2 hb3
      hb4 hb5 hb6
      (by norm_num at hlt ⊢; exact hlt) (lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 hb5 hb6)
        (Or.inr hdisj_2)
    norm_num at hres ⊢; linarith

theorem nliLp_6404645741 : Kepler.Assembly.lpIneqProp "6404645741" := by
  unfold Kepler.Assembly.lpIneqProp; simp only [show "6404645741" ∈ Kepler.Assembly.lpIneqIds by
    decide, ↓reduceIte]; exact lpStmt_6404645741

theorem lpStmt_1968758929 : Kepler.Assembly.lpIneqStatement_102 := fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  => by
  rcases close_lp829_scout3d (cTanQ := ⟨29, 9⟩) (cTauQ := ⟨21, 99⟩) (cTan := 29 / 10) (cTau := 21 /
    100)
    (by norm_num [qrToQ_def]) (by norm_num [qrToQ_def]) (by norm_num) rfl
      Shards.cert_W5b_1968758929_scout3d
    h1 h2 h3 h4 (by norm_num at h5 ⊢; exact h5) h6 with h | h
  · left; norm_num at h ⊢; exact h
  · right; norm_num at h ⊢; linarith

theorem nliLp_1968758929 : Kepler.Assembly.lpIneqProp "1968758929" := by
  unfold Kepler.Assembly.lpIneqProp; simp only [show "1968758929" ∈ Kepler.Assembly.lpIneqIds by
    decide, ↓reduceIte]; exact lpStmt_1968758929

theorem lpStmt_6723997360 : Kepler.Assembly.lpIneqStatement_103 := fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  => by
  rcases close_lp829_scout3d (cTanQ := ⟨81, 19⟩) (cTauQ := ⟨501, 1999⟩) (cTan := 81 / 20) (cTau :=
    501 / 2000)
    (by norm_num [qrToQ_def]) (by norm_num [qrToQ_def]) (by norm_num) rfl
      Shards.cert_W5b_6723997360_scout3d
    h1 h2 h3 h4 (by norm_num at h5 ⊢; exact h5) h6 with h | h
  · left; norm_num at h ⊢; exact h
  · right; norm_num at h ⊢; linarith

theorem nliLp_6723997360 : Kepler.Assembly.lpIneqProp "6723997360" := by
  unfold Kepler.Assembly.lpIneqProp; simp only [show "6723997360" ∈ Kepler.Assembly.lpIneqIds by
    decide, ↓reduceIte]; exact lpStmt_6723997360

/-! ## 5. Wave W5b Theorem 6/7: `nliLp_2608321088x` (`lpIneqStatement_108`) -/

private theorem upsX_gt30_252 {a b e : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (he : 2 ≤ e ∧ e ≤ 63 / 25) :
    (30 : ℝ) < upsX (a * a) (b * b) (e * e) := by
  rw [upsX_heron]
  have h1 : (96 / 10 : ℝ) < (a + b + e) * (a + b - e) := by
    rw [show (a + b + e) * (a + b - e) = (a + b) ^ 2 - e ^ 2 by ring]
    have hlo : (4 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_self_le_mul_self (by norm_num) (by linarith)
    have hhi : e ^ 2 ≤ (63 / 25 : ℝ) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_self_le_mul_self (by linarith) he.2
    linarith
  have h2 : (37 / 10 : ℝ) < (a - b + e) * (-a + b + e) := by
    rw [show (a - b + e) * (-a + b + e) = e ^ 2 - (a - b) ^ 2 by ring]
    have hlo : (2 : ℝ) ^ 2 ≤ e ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_self_le_mul_self (by norm_num) he.1
    have hab : |a - b| ≤ 13 / 25 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hhi : (a - b) ^ 2 ≤ (13 / 25 : ℝ) ^ 2 := by
      rw [← sq_abs (a - b), pow_two, pow_two]; exact mul_self_le_mul_self (abs_nonneg _) hab
    linarith
  linarith [mul_lt_mul' h1.le h2 (by norm_num) (by linarith)]

private theorem deltaY_pos_260 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 := sq_mem_252 h1; have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hx4 := sq_mem_252_301 h4; have hx5 := sq_mem_252 h5; have hx6 := sq_mem_252 h6
  have hc : Kepler.Nli.Slim.DeltaXCorners.allCornersDeltaXZ
      40000 63504 40000 63504 40000 63504 63504 90601 40000 63504 40000 63504 = true := by
    decide +kernel
  exact deltaX_pos_of_allCornersDeltaXZ 10000 40000 63504 40000 63504 40000 63504 63504 90601 40000
    63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc
    ⟨by linarith only [hx1.1], by linarith only [hx1.2]⟩ ⟨by linarith only [hx2.1], by linarith only
      [hx2.2]⟩
    ⟨by linarith only [hx3.1], by linarith only [hx3.2]⟩ ⟨by linarith only [hx4.1], by linarith only
      [hx4.2]⟩
    ⟨by linarith only [hx5.1], by linarith only [hx5.2]⟩ ⟨by linarith only [hx6.1], by linarith only
      [hx6.2]⟩

private theorem lp2608_d4Pin_spec :
    ExtSpecSound (.cleanDeriv 0 false ⟨7573, 9999⟩) Shards.box_W5b_2608321088x_d4Pin
      (cleanDerivTarget 0 false (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ)) :=
  specExt_cleanDeriv 0 false ⟨7573, 9999⟩ Shards.box_W5b_2608321088x_d4Pin

private theorem lp2608_main4d_euler_spec :
    let cy260 : Fin 6 → OxI.QR := vec6 ⟨0, 0⟩ ⟨27, 199⟩ ⟨23, 199⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    ExtSpecSound (.eulerTaum ⟨7573, 9999⟩ ⟨-18341, 9999⟩ cy260) Shards.box_W5b_2608321088x_main4d
      (eulerTaumTarget (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) (qrToQ (⟨-18341, 9999⟩ : OxI.QR) : ℝ)
        (fun i => (qrToQ (cy260 i) : ℝ))) := by
  intro cy260
  have hcoords : ∀ x, (tBox Shards.box_W5b_2608321088x_main4d).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      x 3 = 63 / 25 ∧ (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := fun x hxr => by
    have h0 := hxr 0; have h1' := hxr 1; have h2' := hxr 2
    have h3' := hxr 3; have h4' := hxr 4; have h5' := hxr 5
    simp only [tBox, Shards.box_W5b_2608321088x_main4d, vec6, qr2_val, qr252_val]
      at h0 h1' h2' h3' h4' h5'
    exact ⟨⟨h0.1, le_trans h0.2 (by norm_num)⟩, h1', h2', le_antisymm h3'.2 h3'.1, h4', h5'⟩
  exact specExt_eulerTaum ⟨7573, 9999⟩ ⟨-18341, 9999⟩ cy260 Shards.box_W5b_2608321088x_main4d
    (fun x hx => by obtain ⟨h0b, h1', h2', _, _, _⟩ := hcoords x hx; exact ⟨by linarith only
      [h0b.1], by linarith only [h1'.1], by linarith only [h2'.1]⟩)
    (fun x hx => by obtain ⟨h0b, h1', _, _, _, h5'⟩ := hcoords x hx; exact upsX_pos_tri h0b h1' ⟨by
      linarith only [h5'.1], by linarith only [h5'.2]⟩)
    (fun x hx => by
      obtain ⟨_, h1', h2', h3eq, _, _⟩ := hcoords x hx
      rw [h3eq]
      exact upsX_pos_tri h1' h2' ⟨by norm_num, by norm_num⟩)
    (fun x hx => by obtain ⟨h0b, _, h2', _, h4', _⟩ := hcoords x hx; exact upsX_pos_tri h0b h2' ⟨by
      linarith only [h4'.1], by linarith only [h4'.2]⟩)
    (fun x hx => by
      obtain ⟨h0b, h1', h2', h3eq, h4', h5'⟩ := hcoords x hx
      unfold twoEulerAY; have s0 := sq_mem_252 h0b; have s1 := sq_mem_252 h1'; have s2 := sq_mem_252
        h2'
      have s3 := sq_mem_252 ⟨by linarith only [h3eq], by linarith only [h3eq]⟩; have s4 :=
        sq_mem_252 h4'; have s5 := sq_mem_252 h5'
      have hp01 : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos (by linarith only [h0b.1]) (by linarith
        only [h1'.1])) (by linarith only [h2'.1])
      have ht1 : 0 < x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) := mul_pos (by linarith only [h0b.1])
        (by linarith only [s1.1, s2.1, s3.2])
      have ht2 : 0 < x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) := mul_pos (by linarith only [h1'.1])
        (by linarith only [s0.1, s2.1, s4.2])
      have ht3 : 0 < x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) := mul_pos (by linarith only [h2'.1])
        (by linarith only [s0.1, s1.1, s5.2])
      linarith only [hp01, ht1, ht2, ht3])

theorem lpStmt_2608321088x : Kepler.Assembly.lpIneqStatement_108 := fun y1 y2 y3 y4 y5 y6 h1 h2 h3
  h4 h5 h6 => by
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100 := by norm_num at h4 ⊢; exact h4
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases h23 : y2 < y3
  · exact Or.inr (Or.inr h23)
  · left; have h32 : y3 ≤ y2 := not_lt.mp h23
    have hd4Pin : ∀ c, 63 / 25 ≤ c → c ≤ 301 / 100 → 0 < cleanDerivTarget 0 false (7573 / 10000)
      (vec6 y1 y2 y3 c y5 y6) := fun c hc1 hc2 => by
      have h := checkSimTreeExt_1_sound _ _ none Shards.box_W5b_2608321088x_d4Pin lp2608_d4Pin_spec
        [(2, 1)] Shards.tree_W5b_2608321088x_d4Pin Shards.cert_W5b_2608321088x_d4Pin (vec6 y1 y2 y3
          c y5 y6)
        (mem_tBox_vec6
          (by simp only [Shards.box_W5b_2608321088x_d4Pin, vec6, qr2_val, qr252_val]; exact hb1)
          (by simp only [Shards.box_W5b_2608321088x_d4Pin, vec6, qr2_val, qr252_val]; exact hb2)
          (by simp only [Shards.box_W5b_2608321088x_d4Pin, vec6, qr2_val, qr252_val]; exact hb3)
          (by simp only [Shards.box_W5b_2608321088x_d4Pin, vec6, qr252_val, qr301_val]; exact ⟨hc1,
            hc2⟩)
          (by simp only [Shards.box_W5b_2608321088x_d4Pin, vec6, qr2_val, qr252_val]; exact hb5)
          (by simp only [Shards.box_W5b_2608321088x_d4Pin, vec6, qr2_val, qr252_val]; exact hb6))
        (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h32) trivial
      rwa [qr7573_val] at h
    have hstep1 := (taumCombo_monoOn_y4 (7573 / 10000) y1 y2 y3 (63 / 25) y4 y5 y6 (by linarith) (by
      linarith) (by linarith) (by norm_num) hb4.1
      (fun c hc => ⟨deltaY_pos_260 hb1 hb2 hb3 ⟨hc.1, le_trans hc.2 hb4.2⟩ hb5 hb6, upsX_pos_tri hb2
        hb3 ⟨by linarith [hc.1], by linarith [hc.2, hb4.2]⟩⟩)
      (fun c hc => by simpa [cleanDerivTarget, vec6] using hd4Pin c hc.1.le (le_trans hc.2.le
        hb4.2))) ⟨le_rfl, hb4.1⟩ ⟨hb4.1, le_rfl⟩ hb4.1
    have hstep2 := (taumCombo_monoOn_y1_alg (7573 / 10000) 2 (63 / 25) y2 y3 (63 / 25) y5 y6 (by
      linarith) (by linarith) (by norm_num)
      (fun c hc => ⟨deltaY_pos_260 hc hb2 hb3 (by norm_num) hb5 hb6, upsX_pos_tri hc hb2 ⟨by
        linarith, by linarith⟩, upsX_pos_tri hc hb3 ⟨by linarith, by linarith⟩⟩)
      (fun c hc => d1_pos_260 hc hb2 hb3 hb5 hb6 h32)) ⟨le_rfl, by norm_num⟩ hb1 hb1.1
    let cy260 : Fin 6 → OxI.QR := vec6 ⟨0, 0⟩ ⟨27, 199⟩ ⟨23, 199⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    have hpos := checkSimTreeExt_1_sound _ _ none Shards.box_W5b_2608321088x_main4d
      lp2608_main4d_euler_spec
      [(2, 1)] Shards.tree_W5b_2608321088x_main4d Shards.cert_W5b_2608321088x_main4d (vec6 2 y2 y3
        (63 / 25) y5 y6)
      (mem_tBox_vec6
        (by simp only [Shards.box_W5b_2608321088x_main4d, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩)
        (by simp only [Shards.box_W5b_2608321088x_main4d, vec6, qr2_val, qr252_val]; exact hb2)
        (by simp only [Shards.box_W5b_2608321088x_main4d, vec6, qr2_val, qr252_val]; exact hb3)
        (by simp only [Shards.box_W5b_2608321088x_main4d, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩)
        (by simp only [Shards.box_W5b_2608321088x_main4d, vec6, qr2_val, qr252_val]; exact hb5)
        (by simp only [Shards.box_W5b_2608321088x_main4d, vec6, qr2_val, qr252_val]; exact hb6))
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h32) trivial
    unfold eulerTaumTarget at hpos
    rw [Fin.sum_univ_six] at hpos
    simp only [vec6, qrToQ_def] at hpos
    norm_num at hpos ⊢; linarith [hstep1, hstep2]

theorem nliLp_2608321088x : Kepler.Assembly.lpIneqProp "2608321088x" := by
  unfold Kepler.Assembly.lpIneqProp; simp only [show "2608321088x" ∈ Kepler.Assembly.lpIneqIds by
    decide, ↓reduceIte]; exact lpStmt_2608321088x

/-! ## 6. Wave W5b Theorem 7/7: `nliLp_3508342905` (`lpIneqStatement_111`) -/

private theorem delta234_anti_y4 {y2 y3 t1 t2 : ℝ}
    (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (ht1 : 301 / 100 ≤ t1) (ht12 : t1 ≤
      t2) :
    deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t2 * t2) 4 4 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3)
      (t1 * t1) 4 4 := by
  have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hd : deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t1 * t1) 4 4 - deltaX (3969 / 625) (y2 * y2)
    (y3 * y3) (t2 * t2) 4 4 =
      (t2 * t2 - t1 * t1) * (3969 / 625 * (t1 * t1 + t2 * t2) + 3969 / 625 * (3969 / 625) + y2 * y2
        * y3 * y3 + 16
        - 3969 / 625 * (y2 * y2 + y3 * y3 + 8) - 4 * (y2 * y2 + y3 * y3)) := by unfold deltaX; ring
  have hfac : 0 ≤ 3969 / 625 * (t1 * t1 + t2 * t2) + 3969 / 625 * (3969 / 625) + y2 * y2 * y3 * y3 +
    16
      - 3969 / 625 * (y2 * y2 + y3 * y3 + 8) - 4 * (y2 * y2 + y3 * y3) := by
    have h1' : (90601 / 10000 : ℝ) ≤ t1 * t1 := le_trans (by norm_num) (mul_self_le_mul_self (by
      norm_num) ht1)
    have h2' : (90601 / 10000 : ℝ) ≤ t2 * t2 := le_trans (by norm_num) (mul_self_le_mul_self (by
      norm_num) (le_trans ht1 ht12))
    have h23 : (16 : ℝ) ≤ y2 * y2 * (y3 * y3) := le_trans (by norm_num) (mul_le_mul hx2.1 hx3.1 (by
      norm_num) (by linarith))
    linarith
  have hd_nn : 0 ≤ t2 * t2 - t1 * t1 := sub_nonneg.mpr (mul_self_le_mul_self (by linarith) ht12)
  linarith [mul_nonneg hd_nn hfac]

private theorem lp3508_d4Pin_spec :
    ExtSpecSound (.cleanDeriv 0 false ⟨7573, 9999⟩) Shards.box_W5b_3508342905_d4Pin
      (cleanDerivTarget 0 false (7573 / 10000)) := by
  have h := specExt_cleanDeriv 0 false ⟨7573, 9999⟩ Shards.box_W5b_3508342905_d4Pin
  rwa [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨7573, 9999⟩ : ℝ) = 7573 / 10000 from
    qr7573_val] at h

private theorem sqrt_ge_quad_98_622 {t : ℝ} (hlo : 98 ≤ t) (hhi : t ≤ 622) :
    5419 / 1000 + (581 / 12500 : ℝ) * t - (2 / 78125 : ℝ) * t ^ 2 ≤ Real.sqrt t := by
  have hlin_nn : 0 ≤ 5419 / 1000 + (581 / 12500 : ℝ) * t - (2 / 78125 : ℝ) * t ^ 2 := by
    have htsq : t ^ 2 ≤ 622 * t := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hhi (by
      linarith)
    linarith
  rw [Real.le_sqrt hlin_nn (by linarith)]
  have hP : 0 ≤ t - (5419 / 1000 + (581 / 12500 : ℝ) * t - (2 / 78125 : ℝ) * t ^ 2) ^ 2 := by
    by_cases h1 : t ≤ 272
    · exact bern4_nonneg hlo h1 (by norm_num) pos_rat_nn pos_rat_nn pos_rat_nn pos_rat_nn pos_rat_nn
        (c0 := 1313500227679 / 390625000000) (c1 := 4597968036181 / 390625000000)
        (c2 := 5475635919859 / 390625000000) (c3 := 5038628470201 / 390625000000)
        (c4 := 4144411417639 / 390625000000) (by ring)
    · by_cases h2 : t ≤ 447
      · exact bern4_nonneg (le_of_not_ge h1) h2 (by norm_num) pos_rat_nn pos_rat_nn pos_rat_nn
          pos_rat_nn pos_rat_nn
          (c0 := 4144411417639 / 390625000000) (c1 := 1622527593307 / 195312500000)
          (c2 := 5649656905517 / 1171875000000) (c3 := 465618756657 / 195312500000)
          (c4 := 1021345571039 / 390625000000) (by ring)
      · exact bern4_nonneg (le_of_not_ge h2) hhi (by norm_num) pos_rat_nn pos_rat_nn pos_rat_nn
          pos_rat_nn pos_rat_nn
          (c0 := 1021345571039 / 390625000000) (c1 := 277863407191 / 97656250000)
          (c2 := 6730953598217 / 1171875000000) (c3 := 1262543258241 / 97656250000)
          (c4 := 9923153879439 / 390625000000) (by ring)
  linarith

private theorem pi2_add_atan_ge_lin45 {t : ℝ} (ht : t ≤ 1) :
    (3 / 2 : ℝ) + (4 / 5 : ℝ) * t ≤ Real.pi / 2 + Real.arctan t := by
  let h : ℝ → ℝ := fun u => Real.pi / 2 + Real.arctan u - (4 / 5 : ℝ) * u - 3 / 2
  have hhd : ∀ u : ℝ, HasDerivAt h (1 / (1 + u ^ 2) - 4 / 5) u := fun u =>
    ((((Real.hasDerivAt_arctan u).const_add (Real.pi / 2)).sub
      ((hasDerivAt_id u).const_mul (4 / 5 : ℝ))).sub_const _).congr_deriv (by simp [one_div])
  have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by
    have hm := Kepler.Nli.Engines.OxCompact.pi_bounds_real.1; push_cast at hm; linarith
  have hneg : 0 ≤ h (-1 / 2) := by
    have hp5 := (arctan_taylor_bound (x := (1 / 2 : ℝ)) (by norm_num)).2
    have hEq : Real.arctan (-1 / 2 : ℝ) = -Real.arctan (1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.arctan_neg]
    simp only [h]; rw [hEq]; norm_num at hp5; linarith
  have htop : 0 ≤ h 1 := by simp only [h, Real.arctan_one]; linarith
  have hd_sign : ∀ u : ℝ, (1 / 4 ≤ u ^ 2 → deriv h u ≤ 0) ∧ (u ^ 2 ≤ 1 / 4 → 0 ≤ deriv h u) := fun u
    => by
    rw [(hhd u).deriv]
    have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
    exact ⟨fun hu => by rw [sub_nonpos, div_le_div_iff₀ hpos (by norm_num)]; linarith,
           fun hu => by rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hpos]; linarith⟩
  have hres : 0 ≤ h t := by
    by_cases h1 : t ≤ -1 / 2
    · exact le_trans hneg (antitoneOn_of_deriv_nonpos (convex_Iic (-1 / 2))
        (fun u _ => (hhd u).continuousAt.continuousWithinAt)
        (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
        (fun u hu => (hd_sign u).1 (by
          have h1 : u ≤ -1 / 2 := interior_subset hu
          have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 / 2 : ℝ) ≤
            -u)
          linarith))
        h1 Set.self_mem_Iic h1)
    · by_cases h2 : t ≤ 1 / 2
      · exact le_trans hneg (monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) (1 / 2))
          (fun u _ => (hhd u).continuousAt.continuousWithinAt)
          (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            have ha : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
            have hsq : u ^ 2 ≤ 1 / 4 := by
              rw [← sq_abs u, pow_two]
              exact le_trans (mul_self_le_mul_self (abs_nonneg u) ha) (by norm_num)
            exact (hd_sign u).2 hsq)
          ⟨le_rfl, by norm_num⟩ ⟨le_of_not_ge h1, h2⟩ (le_of_not_ge h1))
      · exact le_trans htop (antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
          (fun u _ => (hhd u).continuousAt.continuousWithinAt)
          (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hu.1.le
            exact (hd_sign u).1 (by linarith))
          ⟨le_of_not_ge h2, ht⟩ ⟨by norm_num, le_rfl⟩ ht)
  simp only [h] at hres; linarith

private theorem deltaY_le_622_3508 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    deltaY y1 y2 y3 (301 / 100) y5 y6 ≤ 622 := by
  have hx1 := sq_mem_252 h1; have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hx5 := sq_mem_252 h5; have hx6 := sq_mem_252 h6
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 : ℝ := (301 / 100) * (301 / 100); set x5 := y5 * y5; set x6 := y6 * y6
  set s1 := x1 + x4; set s2 := x2 + x5; set s3 := x3 + x6
  set d1 := x1 - x4; set d2 := x2 - x5; set d3 := x3 - x6
  have hx4 : x4 = 90601 / 10000 := by norm_num [x4]
  have hs1 : 130601 / 10000 ≤ s1 ∧ s1 ≤ 154105 / 10000 := by dsimp only [s1]; exact ⟨by linarith, by
    linarith⟩
  have hs2 : 8 ≤ s2 ∧ s2 ≤ 7938 / 625 := by dsimp only [s2]; exact ⟨by linarith, by linarith⟩
  have hs3 : 8 ≤ s3 ∧ s3 ≤ 7938 / 625 := by dsimp only [s3]; exact ⟨by linarith, by linarith⟩
  have hschur : 0 ≤ s1 ^ 3 + s2 ^ 3 + s3 ^ 3 - s1 ^ 2 * s2 - s1 ^ 2 * s3 - s2 ^ 2 * s1 - s2 ^ 2 * s3
    -
      s3 ^ 2 * s1 - s3 ^ 2 * s2 + 3 * s1 * s2 * s3 := by
    have hstep : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → b ≤ a → c ≤ b →
        0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := fun a b c _ hb
          hc hba hcb => by
      have : a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) =
          (a - b) * (a * (a - c) - b * (b - c)) + c * (a - c) * (b - c) := by ring
      rw [this]
      have hf2 : 0 ≤ a * (a - c) - b * (b - c) := by
        rw [show a * (a - c) - b * (b - c) = (a - b) * (a + b - c) by ring]
        exact mul_nonneg (by linarith) (by linarith)
      exact add_nonneg (mul_nonneg (by linarith) hf2)
        (mul_nonneg (mul_nonneg hc (by linarith)) (by linarith))
    have hS : 0 ≤ s1 * (s1 - s2) * (s1 - s3) + s2 * (s2 - s1) * (s2 - s3) + s3 * (s3 - s1) * (s3 -
      s2) := by
      rcases le_total s2 s3 with h23 | h32
      · linarith [hstep s1 s3 s2 (by linarith) (by linarith) (by linarith) (by linarith) h23]
      · linarith [hstep s1 s2 s3 (by linarith) (by linarith) (by linarith) (by linarith) h32]
    linarith [show s1 ^ 3 + s2 ^ 3 + s3 ^ 3 - s1 ^ 2 * s2 - s1 ^ 2 * s3 - s2 ^ 2 * s1 - s2 ^ 2 * s3
      -
        s3 ^ 2 * s1 - s3 ^ 2 * s2 + 3 * s1 * s2 * s3 =
        s1 * (s1 - s2) * (s1 - s3) + s2 * (s2 - s1) * (s2 - s3) + s3 * (s3 - s1) * (s3 - s2) by
          ring]
  have hquad : 0 ≤ d1 ^ 2 * (s2 + s3 - s1) + d2 ^ 2 * (s1 + s3 - s2) + d3 ^ 2 * (s1 + s2 - s3) - 2 *
    d1 * d2 * d3 := by
    have hd1_sq : d1 ^ 2 ≤ 64 := by
      have ha : |d1| ≤ 8 := by dsimp only [d1]; rw [hx4, abs_le]; constructor <;> linarith
      rw [← sq_abs d1, pow_two]; exact le_trans (mul_self_le_mul_self (abs_nonneg _) ha) (by
        norm_num)
    have hq0 : 0 ≤ 8 * d2 ^ 2 + 8 * d3 ^ 2 - 2 * d1 * d2 * d3 := by
      rw [show 8 * d2 ^ 2 + 8 * d3 ^ 2 - 2 * d1 * d2 * d3 = 8 * (d2 - d1 * d3 / 8) ^ 2 + d3 ^ 2 * (8
        - d1 ^ 2 / 8) by ring]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (by
        linarith))
    have ht1 : 0 ≤ d1 ^ 2 * (s2 + s3 - s1) := mul_nonneg (sq_nonneg _) (by linarith)
    have ht2 : 8 * d2 ^ 2 ≤ d2 ^ 2 * (s1 + s3 - s2) := by
      linarith [mul_le_mul_of_nonneg_left (show 8 ≤ s1 + s3 - s2 by linarith) (sq_nonneg d2)]
    have ht3 : 8 * d3 ^ 2 ≤ d3 ^ 2 * (s1 + s2 - s3) := by
      linarith [mul_le_mul_of_nonneg_left (show 8 ≤ s1 + s2 - s3 by linarith) (sq_nonneg d3)]
    linarith
  have hid : s1 * s2 * s3 - 4 * deltaX x1 x2 x3 x4 x5 x6 =
      (s1 ^ 3 + s2 ^ 3 + s3 ^ 3 - s1 ^ 2 * s2 - s1 ^ 2 * s3 - s2 ^ 2 * s1 - s2 ^ 2 * s3 -
        s3 ^ 2 * s1 - s3 ^ 2 * s2 + 3 * s1 * s2 * s3) +
      (d1 ^ 2 * (s2 + s3 - s1) + d2 ^ 2 * (s1 + s3 - s2) + d3 ^ 2 * (s1 + s2 - s3) - 2 * d1 * d2 *
        d3) := by
    simp only [s1, s2, s3, d1, d2, d3, deltaX]; ring
  have h12 : s1 * s2 ≤ (154105 / 10000 : ℝ) * (7938 / 625) :=
    mul_le_mul hs1.2 hs2.2 (by linarith) (by norm_num)
  have hprod : s1 * s2 * s3 ≤ 4 * 622 :=
    le_trans (mul_le_mul h12 hs3.2 (by linarith) (by norm_num)) (by norm_num)
  change deltaX x1 x2 x3 x4 x5 x6 ≤ 622; linarith

private theorem d1_negative_delta_upper_3508 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hP301 : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) 4 4)
    (hsD_ge : (98 / 10 : ℝ) ≤ Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6)) :
    -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (y5 * y5) (y6 * y6) ≤
      2 * y1 * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 : ℝ := (301 / 100) * (301 / 100); set x5 := y5 * y5; set x6 := y6 * y6
  set d41 := deltaX4 x1 x2 x3 x4 x5 x6
  have hx1 := sq_mem_252 h1; have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hx5 := sq_mem_252 h5; have hx6 := sq_mem_252 h6
  have hx23_ge : (916 / 100 : ℝ) ≤ x2 + x3 := by
    by_contra hlt; push Not at hlt
    have hs_lo : 8 ≤ x2 + x3 := by linarith
    have hid : deltaX (3969 / 625) x2 x3 x4 4 4 =
        -(57132663711592 / 100000000000 : ℝ) + (9377565904 / 100000000 : ℝ) * (x2 + x3) -
          (90601 / 40000 : ℝ) * (x2 + x3) ^ 2 - (69399 / 40000 : ℝ) * (x2 - x3) ^ 2 := by
      simp only [deltaX, x4]; ring
    have hP_lt : deltaX (3969 / 625) x2 x3 x4 4 4 < 98 := by
      rw [hid]
      set s := x2 + x3
      have hinc : (9377565904 / 100000000 : ℝ) * (916 / 100 - s) -
          (90601 / 40000 : ℝ) * ((916 / 100) ^ 2 - s ^ 2) =
          (916 / 100 - s) * (9377565904 / 100000000 - (90601 / 40000) * (916 / 100 + s)) := by ring
      have hpos_m : 0 ≤ (916 / 100 - s) * (9377565904 / 100000000 - (90601 / 40000) * (916 / 100 +
        s)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [sq_nonneg (x2 - x3)]
    linarith
  have hmono : deltaX4 x1 x2 x3 x4 4 4 ≤ d41 := by
    have hid : d41 - deltaX4 x1 x2 x3 x4 4 4 = (x5 - 4) * (x1 + x2 - x6) + (x6 - 4) * (x1 + x3 -
      4) := by
      simp only [d41, deltaX4]; ring
    linarith [mul_nonneg (show 0 ≤ x5 - 4 by linarith) (show 0 ≤ x1 + x2 - x6 by linarith),
      mul_nonneg (show 0 ≤ x6 - 4 by linarith) (show 0 ≤ x1 + x3 - 4 by linarith)]
  have hbase : -deltaX4 x1 x2 x3 x4 4 4 ≤ x1 * (74 / 10) := by
    have hid : -deltaX4 x1 x2 x3 x4 4 4 =
        x1 * (x1 + 2 * x4 - 8 - (x2 + x3)) + (x2 - 4) * (x3 - 4) := by
      simp only [deltaX4]; ring
    have hamgm : (x2 - 4) * (x3 - 4) ≤ ((x2 + x3 - 8) / 2) ^ 2 := by
      linarith [sq_nonneg (x2 - x3)]
    have hconv : ((x2 + x3 - 8) / 2) ^ 2 - x1 * (x2 + x3) ≤
        max (((916 / 100 - 8) / 2) ^ 2 - x1 * (916 / 100))
            (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625)) := by
      set s := x2 + x3
      have hs_hi : s ≤ 7938 / 625 := by dsimp only [s]; linarith only [hx2.2, hx3.2]
      have h2' : (7938 / 625 - s) ≥ 0 := by linarith
      have hq : ((s - 8) / 2) ^ 2 - x1 * s ≤
          ((7938 / 625 - s) * (((916 / 100 - 8) / 2) ^ 2 - x1 * (916 / 100)) +
           (s - 916 / 100) * (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625))) / (7938 / 625 - 916
             / 100) := by
        rw [le_div_iff₀ (by norm_num)]
        have hdiff : ((7938 / 625 - s) * (((916 / 100 - 8) / 2) ^ 2 - x1 * (916 / 100)) +
            (s - 916 / 100) * (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625))) -
            (((s - 8) / 2) ^ 2 - x1 * s) * (7938 / 625 - 916 / 100) =
            (7938 / 625 - 916 / 100) / 4 * ((7938 / 625 - s) * (s - 916 / 100)) := by ring
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ (7938 / 625 - 916 / 100) / 4)
          (mul_nonneg h2' (show 0 ≤ s - 916 / 100 by linarith))]
      have hmax : (7938 / 625 - s) * (((916 / 100 - 8) / 2) ^ 2 - x1 * (916 / 100)) +
           (s - 916 / 100) * (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625)) ≤
          (7938 / 625 - 916 / 100) * max (((916 / 100 - 8) / 2) ^ 2 - x1 * (916 / 100))
            (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625)) := by
        have hm1 := mul_le_mul_of_nonneg_left (le_max_left (((916 / 100 - 8) / 2) ^ 2 - x1 * (916
          / 100))
            (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625))) h2'
        have hm2 := mul_le_mul_of_nonneg_left (le_max_right (((916 / 100 - 8) / 2) ^ 2 - x1 * (916
          / 100))
            (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625))) (show 0 ≤ s - 916 / 100 by linarith
              only [hx23_ge])
        linarith only [hm1, hm2]
      exact le_trans hq (by rw [div_le_iff₀ (by norm_num)]; linarith only [hmax])
    rw [hid]; norm_num [x4]
    have hmax_le : max (((916 / 100 - 8) / 2) ^ 2 - x1 * (916 / 100))
        (((7938 / 625 - 8) / 2) ^ 2 - x1 * (7938 / 625)) ≤
        x1 * (74 / 10) - x1 * (x1 + 101202 / 10000) := by
      have hq : 0 ≤ (x1 - 4) * (3969 / 625 - x1) := mul_nonneg (by linarith) (by linarith)
      apply max_le
      · have h1r : (x1 * (74 / 10) - x1 * (x1 + 101202 / 10000)) - (((916 / 100 - 8) / 2) ^ 2 - x1
        * (916 / 100)) =
            (x1 - 4) * (3969 / 625 - x1) + (19553 / 5000) * (3969 / 625 - x1) + 722893 / 3125000
              := by ring
        linarith only [h1r, hq, hx1.2]
      · have h2r : (x1 * (74 / 10) - x1 * (x1 + 101202 / 10000)) - (((7938 / 625 - 8) / 2) ^ 2 -
        x1 * (7938 / 625)) =
            (x1 - 4) * (3969 / 625 - x1) + (1849 / 5000) * (3969 / 625 - x1) + 54777631 / 3125000
              := by ring
        linarith only [h2r, hq, hx1.2]
    linarith
  have hx1_y1 : x1 ≤ y1 * (63 / 25) := by
    simp only [x1]; exact mul_le_mul_of_nonneg_left h1.2 (by linarith)
  have hst1 : x1 * (74 / 10) ≤ y1 * (63 / 25) * (74 / 10) := mul_le_mul_of_nonneg_right hx1_y1 (by
    norm_num)
  have hst2 : y1 * (196 / 10) ≤ 2 * y1 * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := by
    have := mul_le_mul_of_nonneg_left hsD_ge (show 0 ≤ 2 * y1 by linarith); linarith
  have hst3 : y1 * (63 / 25) * (74 / 10) ≤ y1 * (196 / 10) := by
    linarith [mul_le_mul_of_nonneg_left (show (63 / 25 : ℝ) * (74 / 10) ≤ 196 / 10 by norm_num)
      (show 0 ≤ y1 by linarith)]
  exact le_trans (neg_le_neg hmono) (le_trans hbase (le_trans hst1 (le_trans hst3 hst2)))

private theorem d1_pos_3508 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (h23 : y2 ≤ y3)
    (hP301 : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) 4 4) :
    0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (301 / 100) y5 y6 := by
  have hΔ_ge : 98 ≤ deltaY y1 y2 y3 (301 / 100) y5 y6 :=
    lp232_deltaY_ge_98 h1 h2 h3 (by norm_num) h5 h6 hP301
  have hΔ_le : deltaY y1 y2 y3 (301 / 100) y5 y6 ≤ 622 := deltaY_le_622_3508 h1 h2 h3 h5 h6
  have hΔ_pos : 0 < deltaY y1 y2 y3 (301 / 100) y5 y6 := by linarith
  have hsD_pos : 0 < Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := Real.sqrt_pos.mpr hΔ_pos
  have hsD_ne : Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) ≠ 0 := ne_of_gt hsD_pos
  have hsD_ge : (98 / 10 : ℝ) ≤ Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := by
    rw [Real.le_sqrt (by norm_num) hΔ_pos.le]; norm_num; linarith
  have hsD_quad := sqrt_ge_quad_98_622 hΔ_ge hΔ_le
  let qa : OxI.QR := ⟨7573, 9999⟩; let q0 : OxI.QR := ⟨27430, 9999⟩
  let q1 : OxI.QR := ⟨23527, 999999⟩; let q2 : OxI.QR := ⟨1296, 99999999⟩; let qs : OxI.QR := ⟨4, 4⟩
  let Fd1 : (Fin 6 → ℝ) → ℝ := fun x =>
    let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
    let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
    let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
    let d41 := deltaX4 x1 x2 x3 x4 x5 x6
    let d42 := deltaX4 x2 x3 x1 x5 x6 x4
    let d43 := deltaX4 x3 x1 x2 x6 x4 x5
    let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 -
      x1) * u135⁻¹)
    let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
    let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
    ((rho (x 0) + (qrToQ qa : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
      ((qrToQ q0 : ℝ) + deltaXY x * ((qrToQ q1 : ℝ) - deltaXY x * (qrToQ q2 : ℝ))) +
      (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ qs : ℝ)) * (x 0 * 2)⁻¹
  have hFpos : 0 < Fd1 (vec6 y1 y2 y3 (301 / 100) y5 y6) := by
    have hd234s := specExt_d234Lt ⟨98, 0⟩ Shards.box_W5b_3508342905_d1Pin
    have hd1s := specExt_d1AlgQuad qa q0 q1 q2 qs Shards.box_W5b_3508342905_d1Pin
    rcases checkSimTreeExt_2_sound _ _ _ _ none Shards.box_W5b_3508342905_d1Pin hd234s hd1s
      [(1, 2)] Shards.tree_W5b_3508342905_d1Pin Shards.cert_W5b_3508342905_d1Pin
      (vec6 y1 y2 y3 (301 / 100) y5 y6)
      (mem_tBox_vec6
        (by simp only [Shards.box_W5b_3508342905_d1Pin, vec6, qr2_val, qr252_val]; exact h1)
        (by simp only [Shards.box_W5b_3508342905_d1Pin, vec6, qr2_val, qr252_val]; exact h2)
        (by simp only [Shards.box_W5b_3508342905_d1Pin, vec6, qr2_val, qr252_val]; exact h3)
        (by simp only [Shards.box_W5b_3508342905_d1Pin, vec6, qr301_val]; exact ⟨le_rfl, le_rfl⟩)
        (by simp only [Shards.box_W5b_3508342905_d1Pin, vec6, qr2_val, qr252_val]; exact h5)
        (by simp only [Shards.box_W5b_3508342905_d1Pin, vec6, qr2_val, qr252_val]; exact h6))
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial with h | h
    · rw [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨98, 0⟩ : ℝ) = 98 from qr98_val] at h;
      simp only [vec6] at h
      unfold yOfX Kepler.Assembly.delta234X at h; rw [show (2 : ℝ) * h0 = 63 / 25 by norm_num [h0]]
        at h; norm_num at h; linarith
    · exact h
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 : ℝ := (301 / 100) * (301 / 100); set x5 := y5 * y5; set x6 := y6 * y6
  set d41 := deltaX4 x1 x2 x3 x4 x5 x6
  have hnd41_ub := d1_negative_delta_upper_3508 h1 h2 h3 h5 h6 hP301 hsD_ge
  set t0 := (-d41) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6))⁻¹
  have hy1_pos : (0 : ℝ) < y1 := by linarith
  have hden_pos : 0 < 2 * y1 * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := by positivity
  have hatan := pi2_add_atan_ge_lin45 (t := t0) (by
    simp only [t0]; rw [← div_eq_mul_inv, div_le_one hden_pos]; exact hnd41_ub)
  have hdih : dihY y1 y2 y3 (301 / 100) y5 y6 = Real.pi / 2 + Real.arctan t0 := by
    have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 /
      100)) (y5 * y5) (y6 * y6)) =
        2 * y1 * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := by
      unfold deltaY
      rw [Real.sqrt_mul (by positivity), show (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1_pos hΔ_pos, hsq]
  have hrho : (2699687 / 8000000 : ℝ) ≤ (25 / 13 : ℝ) * const1 := by
    have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
    push_cast at hm1; linarith
  have hterm1 : (27430 / 10000 : ℝ) + deltaY y1 y2 y3 (301 / 100) y5 y6 *
      ((23527 / 1000000 : ℝ) - deltaY y1 y2 y3 (301 / 100) y5 y6 * (1296 / 100000000 : ℝ)) ≤
      (3 / 2 : ℝ) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := by
    have hc_ge : (8099061 / 16000000 : ℝ) ≤ (3 / 2 : ℝ) * ((25 / 13 : ℝ) * const1) := by linarith
    have hA : (27430 / 10000 : ℝ) + deltaY y1 y2 y3 (301 / 100) y5 y6 *
        ((23527 / 1000000 : ℝ) - deltaY y1 y2 y3 (301 / 100) y5 y6 * (1296 / 100000000 : ℝ)) ≤
        (8099061 / 16000000 : ℝ) * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) := by
      have hmul := mul_le_mul_of_nonneg_left hsD_quad (by norm_num : (0 : ℝ) ≤ 8099061 / 16000000)
      set d := deltaY y1 y2 y3 (301 / 100) y5 y6
      have hquad_d : 0 ≤ (1296 / 100000000 - (8099061 / 16000000) * (2 / 78125)) * d ^ 2 +
          ((8099061 / 16000000) * (581 / 12500) - 23527 / 1000000) * d +
          ((8099061 / 16000000) * (5419 / 1000) - 27430 / 10000) := by
        have h1 : 0 ≤ (1296 / 100000000 - (8099061 / 16000000) * (2 / 78125) : ℝ) * d ^ 2 :=
          mul_nonneg (by norm_num) (sq_nonneg d)
        have h2 : 0 ≤ ((8099061 / 16000000) * (581 / 12500) - 23527 / 1000000 : ℝ) * d :=
          mul_nonneg (by norm_num) (by linarith only [hΔ_pos])
        have h3 : 0 ≤ ((8099061 / 16000000) * (5419 / 1000) - 27430 / 10000 : ℝ) := by norm_num
        linarith only [h1, h2, h3]
      linarith only [hmul, hquad_d]
    linarith only [hA, mul_le_mul_of_nonneg_right hc_ge hsD_pos.le]
  have ht0_mul : t0 * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) = (0 - d41) * (y1 * 2)⁻¹ := by
    simp only [t0]; field_simp [hsD_ne, ne_of_gt hy1_pos]; ring
  have hdih_lb : (27430 / 10000 : ℝ) + deltaY y1 y2 y3 (301 / 100) y5 y6 *
        ((23527 / 1000000 : ℝ) - deltaY y1 y2 y3 (301 / 100) y5 y6 * (1296 / 100000000 : ℝ)) +
        (0 - d41) * (((25 / 13 : ℝ) * const1) * (4 / 5 : ℝ)) * (y1 * 2)⁻¹ ≤
      dihY y1 y2 y3 (301 / 100) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (301 /
        100) y5 y6) := by
    rw [hdih]
    have hA := mul_le_mul_of_nonneg_right hatan (mul_nonneg (by linarith [hrho] : 0 ≤ (25 / 13 : ℝ)
      * const1) hsD_pos.le)
    have hrew : ((3 / 2 : ℝ) + (4 / 5 : ℝ) * t0) * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1
      y2 y3 (301 / 100) y5 y6)) =
        (3 / 2 : ℝ) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6) +
        (0 - d41) * (((25 / 13 : ℝ) * const1) * (4 / 5 : ℝ)) * (y1 * 2)⁻¹ := by
      rw [add_mul, show (4 / 5 : ℝ) * t0 * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3
        (301 / 100) y5 y6)) =
        (t0 * Real.sqrt (deltaY y1 y2 y3 (301 / 100) y5 y6)) * (((25 / 13 : ℝ) * const1) * (4 / 5 :
          ℝ)) by ring, ht0_mul]; ring
    linarith only [hrew, hterm1, hA]
  have hmul : 0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (301 / 100) y5 y6 * Real.sqrt (deltaY y1
    y2 y3 (301 / 100) y5 y6) := by
    have hdd : dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (301 / 100) y5 y6 * Real.sqrt (deltaY y1 y2
      y3 (301 / 100) y5 y6) =
        dihY y1 y2 y3 (301 / 100) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (301
          / 100) y5 y6) +
        (let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
         let d42 := deltaX4 x2 x3 x1 x5 x6 x4; let d43 := deltaX4 x3 x1 x2 x6 x4 x5
         let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 +
           x5 - x1) * u135⁻¹)
         let g2 := (y1 * y2⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
         let g3 := (y1 * y3⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
         (rho y1 + 7573 / 10000) * g1 + rho y2 * g2 + rho y3 * g3) := by
      simp only [dirtyDerivSlot, Fin.val_zero, dirtyDerivCore, x1, x2, x3, x4, x5, x6, d41]
      rw [add_mul, inv_mul_cancel_right₀ hsD_ne]
    rw [hdd]
    have hqa : (qrToQ qa : ℝ) = 7573 / 10000 := qr7573_val
    have hq0 : (qrToQ q0 : ℝ) = 27430 / 10000 := by norm_num [q0, qrToQ_def]
    have hq1 : (qrToQ q1 : ℝ) = 23527 / 1000000 := by norm_num [q1, qrToQ_def]
    have hq2 : (qrToQ q2 : ℝ) = 1296 / 100000000 := by norm_num [q2, qrToQ_def]
    have hqs : (qrToQ qs : ℝ) = 4 / 5 := by norm_num [qs, qrToQ_def]
    dsimp only [Fd1, vec6, deltaXY] at hFpos
    rw [hqa, hq0, hq1, hq2, hqs] at hFpos
    dsimp only [x1, x2, x3, x4, x5, x6, d41, deltaY] at hdih_lb ⊢
    linarith only [hFpos, hdih_lb]
  exact pos_of_mul_pos_left hmul hsD_pos.le

private theorem lp3508_main4d_euler_spec :
    ExtSpecSound (.eulerTaum ⟨7573, 9999⟩ ⟨-1503, 999⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0,
      0⟩))
      Shards.box_W5b_3508342905_main4d
      (eulerTaumTarget (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) (qrToQ (⟨-1503, 999⟩ : OxI.QR) : ℝ)
        (fun i => (qrToQ (vec6 (⟨0, 0⟩ : OxI.QR) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ i) : ℝ))) := by
  have hcoords : ∀ x, (tBox Shards.box_W5b_3508342905_main4d).mem x →
      x 0 = 2 ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      x 3 = 301 / 100 ∧ (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := fun x hxr => by
    have h0 := hxr 0; have h1' := hxr 1; have h2' := hxr 2
    have h3' := hxr 3; have h4' := hxr 4; have h5' := hxr 5
    simp only [tBox, Shards.box_W5b_3508342905_main4d, vec6, qr2_val, qr252_val, qr301_val]
      at h0 h1' h2' h3' h4' h5'
    exact ⟨le_antisymm h0.2 h0.1, h1', h2', le_antisymm h3'.2 h3'.1, h4', h5'⟩
  exact specExt_eulerTaum ⟨7573, 9999⟩ ⟨-1503, 999⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩)
    Shards.box_W5b_3508342905_main4d
    (fun x hx => by obtain ⟨hx0, h1', h2', _, _, _⟩ := hcoords x hx; exact ⟨by linarith only [hx0],
      by linarith only [h1'.1], by linarith only [h2'.1]⟩)
    (fun x hx => by obtain ⟨hx0, h1', _, _, _, h5'⟩ := hcoords x hx; exact upsX_pos_tri ⟨by linarith
      only [hx0], by linarith only [hx0]⟩ h1' ⟨by linarith only [h5'.1], by linarith only [h5'.2]⟩)
    (fun x hx => by
      obtain ⟨_, h1', h2', hx3, _, _⟩ := hcoords x hx
      rw [hx3]
      exact upsX_pos_tri h1' h2' ⟨by norm_num, by norm_num⟩)
    (fun x hx => by obtain ⟨hx0, _, h2', _, h4', _⟩ := hcoords x hx; exact upsX_pos_tri ⟨by linarith
      only [hx0], by linarith only [hx0]⟩ h2' ⟨by linarith only [h4'.1], by linarith only [h4'.2]⟩)
    (fun x hx => by
      obtain ⟨hx0, h1', h2', hx3, h4', h5'⟩ := hcoords x hx
      unfold twoEulerAY; rw [hx0, hx3]
      have s1 := sq_mem_252 h1'; have s2 := sq_mem_252 h2'; have s4 := sq_mem_252 h4'; have s5 :=
        sq_mem_252 h5'
      have hp12 : 4 ≤ x 1 * x 2 := mul_mem_252_252 h1' h2'
      have hm1 : -(11 / 10) * (63 / 25) * (63 / 25) ≤ 2 * (x 1 * x 1 + x 2 * x 2 - (301 / 100) *
        (301 / 100)) := by linarith only [s1.1, s2.1]
      have hm2 : 0 < x 1 * (2 * 2 + x 2 * x 2 - x 4 * x 4) := mul_pos (by linarith only [h1'.1]) (by
        linarith only [s2.1, s4.2])
      have hm3 : 0 < x 2 * (2 * 2 + x 1 * x 1 - x 5 * x 5) := mul_pos (by linarith only [h2'.1]) (by
        linarith only [s1.1, s5.2])
      linarith only [hp12, hm1, hm2, hm3])

private theorem lpStmt_3508342905_wing (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2 * h0) (h2 : 2 ≤ y2 ∧ y2 ≤ 2 * h0) (h3 : 2 ≤ y3 ∧ y3 ≤ 2 * h0)
    (h4 : (3.01 : ℝ) ≤ y4 ∧ y4 ≤ (3.36 : ℝ)) (h5 : 2 ≤ y5 ∧ y5 ≤ 2 * h0) (h6 : 2 ≤ y6 ∧ y6 ≤ 2 * h0)
      (h23 : y2 ≤ y3) :
    ((((((taum y1 y2 y3 y4 y5 y6) - (0.07 : ℝ)) + ((0.7573 : ℝ) * (dihY y1 y2 y3 y4 y5 y6))) -
      (1.433 : ℝ)) > (0 : ℝ)) ∨
      ((yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) (4 : ℝ) (4 : ℝ)) y1 y2 y3 y4 y5
        y6) < (98 : ℝ))) := by
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 301 / 100 ≤ y4 ∧ y4 ≤ 84 / 25 := by norm_num at h4 ⊢; exact h4
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  have hPeq : yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
    unfold yOfX Kepler.Assembly.delta234X
    rw [h2h0]
    norm_num
  by_cases hPlt : deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 < 98
  · exact Or.inr (by rwa [hPeq])
  · left
    have hPge : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := not_lt.mp hPlt
    have hP_seg : ∀ t, 301 / 100 ≤ t → t ≤ y4 → 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t * t)
      4 4 :=
      fun t ht1 ht2 => le_trans hPge (delta234_anti_y4 hb2 hb3 ht1 ht2)
    have hP301 := hP_seg (301 / 100) le_rfl hb4.1
    have hd4Pin : ∀ c, 301 / 100 ≤ c → c ≤ y4 → 0 < cleanDerivTarget 0 false (7573 / 10000) (vec6 y1
      y2 y3 c y5 y6) := fun c hc1 hc2 => by
      rcases checkSimTreeExt_2_sound _ _ _ _ none Shards.box_W5b_3508342905_d4Pin
        (specExt_d234Lt ⟨98, 0⟩ Shards.box_W5b_3508342905_d4Pin) lp3508_d4Pin_spec
        [(1, 2)] Shards.tree_W5b_3508342905_d4Pin Shards.cert_W5b_3508342905_d4Pin (vec6 y1 y2 y3 c
          y5 y6)
        (mem_tBox_vec6
          (by simp only [Shards.box_W5b_3508342905_d4Pin, vec6, qr2_val, qr252_val]; exact hb1)
          (by simp only [Shards.box_W5b_3508342905_d4Pin, vec6, qr2_val, qr252_val]; exact hb2)
          (by simp only [Shards.box_W5b_3508342905_d4Pin, vec6, qr2_val, qr252_val]; exact hb3)
          (by simp only [Shards.box_W5b_3508342905_d4Pin, vec6, qr301_val, qr336_val]; exact ⟨hc1,
            le_trans hc2 hb4.2⟩)
          (by simp only [Shards.box_W5b_3508342905_d4Pin, vec6, qr2_val, qr252_val]; exact hb5)
          (by simp only [Shards.box_W5b_3508342905_d4Pin, vec6, qr2_val, qr252_val]; exact hb6))
        (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial with h |
          h
      · rw [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨98, 0⟩ : ℝ) = 98 from qr98_val] at h;
        simp only [vec6] at h
        unfold yOfX Kepler.Assembly.delta234X at h; rw [h2h0] at h; norm_num at h; linarith [hP_seg
          c hc1 hc2]
      · exact h
    have hstep1 := (taumCombo_monoOn_y4 (7573 / 10000) y1 y2 y3 (301 / 100) y4 y5 y6 (by linarith)
      (by linarith) (by linarith) (by norm_num) hb4.1
      (fun c hc => by
        have lower := lp232_deltaY_ge_98 hb1 hb2 hb3 ⟨hc.1, le_trans hc.2 hb4.2⟩ hb5 hb6
          (hP_seg c hc.1 hc.2)
        exact ⟨by linarith, upsX_pos_tri hb2 hb3 ⟨by linarith [hc.1], by linarith [hc.2, hb4.2]⟩⟩)
      (fun c hc => by simpa [cleanDerivTarget, vec6] using hd4Pin c hc.1.le hc.2.le)) ⟨le_rfl,
        hb4.1⟩ ⟨hb4.1, le_rfl⟩ hb4.1
    have hd1Pin : ∀ c, 2 ≤ c → c ≤ 63 / 25 → 0 < dirtyDerivSlot 0 (7573 / 10000) c y2 y3 (301 / 100)
      y5 y6 := fun c hc1 hc2 =>
      d1_pos_3508 ⟨hc1, hc2⟩ hb2 hb3 hb5 hb6 h23 hP301
    have hstep2 := (taumCombo_monoOn_y1_alg (7573 / 10000) 2 y1 y2 y3 (301 / 100) y5 y6 (by
      linarith) (by linarith) (by norm_num)
      (fun c hc => let hc1 : 2 ≤ c ∧ c ≤ 63 / 25 := ⟨hc.1, le_trans hc.2 hb1.2⟩
        ⟨by linarith [lp232_deltaY_ge_98 hc1 hb2 hb3 (by norm_num) hb5 hb6 hP301],
         upsX_pos_tri hc1 hb2 ⟨by linarith, by linarith⟩, upsX_pos_tri hc1 hb3 ⟨by linarith, by
           linarith⟩⟩)
      (fun c hc => hd1Pin c hc.1 (le_trans hc.2 hb1.2))) ⟨le_rfl, hb1.1⟩ ⟨hb1.1, le_rfl⟩ hb1.1
    rcases checkSimTreeExt_2_sound _ _ _ _ none Shards.box_W5b_3508342905_main4d
      (specExt_d234Lt ⟨98, 0⟩ Shards.box_W5b_3508342905_main4d) lp3508_main4d_euler_spec
      [(1, 2)] Shards.tree_W5b_3508342905_main4d Shards.cert_W5b_3508342905_main4d (vec6 2 y2 y3
        (301 / 100) y5 y6)
      (mem_tBox_vec6
        (by simp only [Shards.box_W5b_3508342905_main4d, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩)
        (by simp only [Shards.box_W5b_3508342905_main4d, vec6, qr2_val, qr252_val]; exact hb2)
        (by simp only [Shards.box_W5b_3508342905_main4d, vec6, qr2_val, qr252_val]; exact hb3)
        (by simp only [Shards.box_W5b_3508342905_main4d, vec6, qr301_val]; exact ⟨le_rfl, le_rfl⟩)
        (by simp only [Shards.box_W5b_3508342905_main4d, vec6, qr2_val, qr252_val]; exact hb5)
        (by simp only [Shards.box_W5b_3508342905_main4d, vec6, qr2_val, qr252_val]; exact hb6))
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial with h | h
    · rw [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨98, 0⟩ : ℝ) = 98 from qr98_val] at h;
      simp only [vec6] at h
      unfold yOfX Kepler.Assembly.delta234X at h; rw [h2h0] at h; norm_num at h; linarith
    · have hc0 : (qrToQ (⟨-1503, 999⟩ : OxI.QR) : ℝ) = -1503 / 1000 := by norm_num [qrToQ_def]
      unfold eulerTaumTarget at h; rw [Fin.sum_univ_six] at h
      simp only [vec6, qr7573_val, hc0, qr0_val, mul_zero, add_zero] at h
      norm_num at h ⊢; linarith [hstep1, hstep2]

theorem lpStmt_3508342905 : Kepler.Assembly.lpIneqStatement_111 := fun y1 y2 y3 y4 y5 y6 h1 h2 h3 h4
  h5 h6 => by
  by_cases h23 : y2 ≤ y3
  · exact lpStmt_3508342905_wing y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · rcases lpStmt_3508342905_wing y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 (le_of_not_ge h23) with hL |
    hR
    · left; have := taumCombo_wing (7573 / 10000) y1 y2 y3 y4 y5 y6; norm_num at hL ⊢; linarith
    · right; rwa [show yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y3 y2 y4
      y6 y5 =
        yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y2 y3 y4 y5 y6 by
          unfold yOfX Kepler.Assembly.delta234X deltaX
          ring] at hR

theorem nliLp_3508342905 : Kepler.Assembly.lpIneqProp "3508342905" := by
  unfold Kepler.Assembly.lpIneqProp; simp only [show "3508342905" ∈ Kepler.Assembly.lpIneqIds by
    decide, ↓reduceIte]; exact lpStmt_3508342905

end Kepler.Nli.Tier1Diet.W64b5b
