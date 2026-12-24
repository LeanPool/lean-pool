/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Slim.DeltaXCorners
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Tagged

/-!
# Close W1Helpers

Kepler.Nli.LpCompact.CloseW1Helpers — Shared Analytic, Symmetry, Multi-DAG, CosElim &
Simplex-Concavity Helpers for Wave W1 LP NLI Closure (`42` theorems).

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Slim.DeltaXCorners
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI vec6 deltaXY boxSplitLeft
  boxSplitRight mk2 mkc mks)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Filter
open scoped Topology BigOperators


/-! ## 1. Elementary Box, `upsX`, `deltaY`, `twoEulerAY`, and `sqrt8` Helpers -/

theorem upsX_pos_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by unfold upsX; ring
  rw [hfac]
  have p0 : 0 < a + b + c := by linarith
  have p1 : 0 < a + b - c := by linarith
  have p2 : 0 < a - b + c := by linarith
  have p3 : 0 < -a + b + c := by linarith
  positivity

theorem sqrt8_eq_real : sqrt8 = Real.sqrt 8 := rfl

theorem sqrt8_le_hi : sqrt8 ≤ (2828427124747 : ℝ) / 1000000000000 := by
  unfold sqrt8; rw [Real.sqrt_le_iff]; constructor <;> norm_num

theorem lo_le_sqrt8 : (2828427124746 : ℝ) / 1000000000000 ≤ sqrt8 := by
  unfold sqrt8; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

theorem lo5_le_sqrt8 : (1414213562373 : ℝ) / 500000000000 ≤ sqrt8 := by
  have h := lo_le_sqrt8; linarith

theorem sqrt8_sq : sqrt8 * sqrt8 = 8 := Real.mul_self_sqrt (by norm_num)

theorem sqrt8_pos : (0 : ℝ) < sqrt8 := Real.sqrt_pos.mpr (by norm_num)

private theorem sq_mem_Icc_of_le {y l u : ℝ} (hl0 : 0 ≤ l) (h : l ≤ y ∧ y ≤ u) :
    l * l ≤ y * y ∧ y * y ≤ u * u :=
  ⟨mul_le_mul h.1 h.1 hl0 (le_trans hl0 h.1),
   mul_le_mul h.2 h.2 (le_trans hl0 h.1) (le_trans (le_trans hl0 h.1) h.2)⟩

private theorem sq_mem_of_bounds {y l u L U : ℝ} (hl0 : 0 ≤ l) (h : l ≤ y ∧ y ≤ u)
    (hL : L ≤ l * l) (hU : u * u ≤ U) : L ≤ y * y ∧ y * y ≤ U :=
  let s := sq_mem_Icc_of_le hl0 h; ⟨le_trans hL s.1, le_trans s.2 hU⟩

/-- `deltaY > 0` on `[2, 2.52]^3 × [2, 3] × [2, 2.52]^2` (covers `[2, 2.52]^6`, `y4 ∈ [2.52, √8]`,
`[√8, 3]`, `[2.52, 2.9]`, `{3}`). -/
theorem deltaY_pos_252_30_4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  have hs := fun {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) => sq_mem_of_bounds (by norm_num) hy (by
    norm_num : (40000 : ℝ) / 10000 ≤ 2 * 2) (by norm_num : (63 / 25 : ℝ) * (63 / 25) ≤ 63504 /
    10000)
  have hs4 := sq_mem_of_bounds (by norm_num) h4 (by norm_num : (40000 : ℝ) / 10000 ≤ 2 * 2) (by
    norm_num : (3 : ℝ) * 3 ≤ 90000 / 10000)
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 90000 40000 63504 40000 63504
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (hs h1) (hs h2) (hs h3) hs4 (hs h5) (hs h6)

/-- `deltaY > 0` on `[2, 2.52]^3 × [√8, 3.01] × [2, 2.52]^2`. -/
theorem deltaY_pos_252_301_4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : sqrt8 ≤ y4 ∧ y4 ≤ 301 / 100)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  have hs := fun {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) => sq_mem_of_bounds (by norm_num) hy (by
    norm_num : (40000 : ℝ) / 10000 ≤ 2 * 2) (by norm_num : (63 / 25 : ℝ) * (63 / 25) ≤ 63504 /
    10000)
  have hs4 := sq_mem_of_bounds (le_of_lt sqrt8_pos) h4 (by rw [sqrt8_sq]; norm_num : (80000 : ℝ) /
    10000 ≤ sqrt8 * sqrt8) (by norm_num : (301 / 100 : ℝ) * (301 / 100) ≤ 90601 / 10000)
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 80000 90601 40000 63504 40000 63504
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (hs h1) (hs h2) (hs h3) hs4 (hs h5) (hs h6)

/-- `deltaY > 0` on `[2, 2.52]^4 × [2, 2828427124747/10^12]^2` (covers `y5, y6 ≤ SQRT8_HI`). -/
theorem deltaY_pos_252_s8_56 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  have hs := fun {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) => sq_mem_of_bounds (by norm_num) hy (by
    norm_num : (40000 : ℝ) / 10000 ≤ 2 * 2) (by norm_num : (63 / 25 : ℝ) * (63 / 25) ≤ 63504 /
    10000)
  have hs8 := fun {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 2828427124747 / 1000000000000) => sq_mem_of_bounds (by
    norm_num) hy (by norm_num : (40000 : ℝ) / 10000 ≤ 2 * 2) (by norm_num : (2828427124747 /
    1000000000000 : ℝ) * (2828427124747 / 1000000000000) ≤ 80001 / 10000)
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 63504 40000 80001 40000 80001
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (hs h1) (hs h2) (hs h3) (hs h4) (hs8 h5) (hs8 h6)

theorem twoEulerAY_pos_wide {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  unfold twoEulerAY
  have hs := fun {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) => sq_mem_Icc_of_le (by norm_num) hy
  have hs4 := sq_mem_Icc_of_le (by norm_num) h4
  have hs5 := sq_mem_Icc_of_le (by norm_num) h5
  have hs6 := sq_mem_Icc_of_le (by norm_num) h6
  have h23 : 4 ≤ y2 * y3 := by linarith [mul_le_mul h2.1 h3.1 (by norm_num : (0 : ℝ) ≤ 2) (by
    linarith [h2.1])]
  have h123 : 8 ≤ y1 * (y2 * y3) := by linarith [mul_le_mul h1.1 h23 (by norm_num : (0 : ℝ) ≤ 4) (by
    linarith [h1.1])]
  have ha1 : -1 ≤ y2 * y2 + y3 * y3 - y4 * y4 := by linarith [(hs h2).1, (hs h3).1, hs4.2]
  have ha2 : -(1 / 1000 : ℝ) ≤ y1 * y1 + y3 * y3 - y5 * y5 := by linarith [(hs h1).1, (hs h3).1,
    hs5.2]
  have ha3 : -(1 / 1000 : ℝ) ≤ y1 * y1 + y2 * y2 - y6 * y6 := by linarith [(hs h1).1, (hs h2).1,
    hs6.2]
  have t1 : (63 / 25 : ℝ) * (-1) ≤ y1 * (y2 * y2 + y3 * y3 - y4 * y4) := by
    by_cases h : 0 ≤ y2 * y2 + y3 * y3 - y4 * y4
    · linarith [mul_nonneg (by linarith [h1.1] : (0 : ℝ) ≤ y1) h]
    · linarith [mul_le_mul_of_nonpos_right h1.2 (le_of_not_ge h), mul_le_mul_of_nonneg_left ha1 (by
      norm_num : (0 : ℝ) ≤ 63 / 25)]
  have t2 : (63 / 25 : ℝ) * (-(1 / 1000)) ≤ y2 * (y1 * y1 + y3 * y3 - y5 * y5) := by
    by_cases h : 0 ≤ y1 * y1 + y3 * y3 - y5 * y5
    · linarith [mul_nonneg (by linarith [h2.1] : (0 : ℝ) ≤ y2) h]
    · linarith [mul_le_mul_of_nonpos_right h2.2 (le_of_not_ge h), mul_le_mul_of_nonneg_left ha2 (by
      norm_num : (0 : ℝ) ≤ 63 / 25)]
  have t3 : (63 / 25 : ℝ) * (-(1 / 1000)) ≤ y3 * (y1 * y1 + y2 * y2 - y6 * y6) := by
    by_cases h : 0 ≤ y1 * y1 + y2 * y2 - y6 * y6
    · linarith [mul_nonneg (by linarith [h3.1] : (0 : ℝ) ≤ y3) h]
    · linarith [mul_le_mul_of_nonpos_right h3.2 (le_of_not_ge h), mul_le_mul_of_nonneg_left ha3 (by
      norm_num : (0 : ℝ) ≤ 63 / 25)]
  linarith

/-! ## 2. `|t_k| < 1` on `[2, 2.52]^6` & One-Sided `deltaX4` Shift Helpers -/

theorem abs_t_lt_one_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    -1 < -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          2))⁻¹ ∧
    -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          2))⁻¹ < 1 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 := sq_mem_of_bounds (by norm_num) h1 (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (63 /
    25 : ℝ) * (63 / 25) ≤ 63504 / 10000)
  have hx2 := sq_mem_of_bounds (by norm_num) h2 (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (63 /
    25 : ℝ) * (63 / 25) ≤ 63504 / 10000)
  have hx3 := sq_mem_of_bounds (by norm_num) h3 (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (63 /
    25 : ℝ) * (63 / 25) ≤ 63504 / 10000)
  have hx4 := sq_mem_of_bounds (by norm_num) h4 (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (63 /
    25 : ℝ) * (63 / 25) ≤ 63504 / 10000)
  have hx5 := sq_mem_of_bounds (by norm_num) h5 (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (63 /
    25 : ℝ) * (63 / 25) ≤ 63504 / 10000)
  have hx6 := sq_mem_of_bounds (by norm_num) h6 (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (63 /
    25 : ℝ) * (63 / 25) ≤ 63504 / 10000)
  set u1 := upsX x1 x2 x6; set u2 := upsX x1 x3 x5; set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  have hu1_eq : u1 = 2 * x1 * (x2 + x6) - x1 * x1 - (x2 - x6) * (x2 - x6) := by unfold u1 upsX; ring
  have hu2_eq : u2 = 2 * x1 * (x3 + x5) - x1 * x1 - (x3 - x5) * (x3 - x5) := by unfold u2 upsX; ring
  have hsq26 : (x2 - x6) * (x2 - x6) ≤ (23504 / 10000 : ℝ) * ((x2 - 4) + (x6 - 4)) := by
    by_cases h : 0 ≤ x2 - x6 <;> nlinarith only [h, hx2.1, hx2.2, hx6.1, hx6.2]
  have hsq35 : (x3 - x5) * (x3 - x5) ≤ (23504 / 10000 : ℝ) * ((x3 - 4) + (x5 - 4)) := by
    by_cases h : 0 ≤ x3 - x5 <;> nlinarith only [h, hx3.1, hx3.2, hx5.1, hx5.2]
  have hu1_lo : 16 * x1 - x1 * x1 ≤ u1 := by nlinarith only [hu1_eq, hsq26, hx1.1, hx2.1, hx6.1]
  have hu2_lo : 16 * x1 - x1 * x1 ≤ u2 := by nlinarith only [hu2_eq, hsq35, hx1.1, hx3.1, hx5.1]
  have hu1_hi : u1 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by nlinarith only [hu1_eq, sq_nonneg (x2
    - x6), hx1.1, hx2.2, hx6.2]
  have hu2_hi : u2 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by nlinarith only [hu2_eq, sq_nonneg (x3
    - x5), hx1.1, hx3.2, hx5.2]
  have hdiff_sq : 9 * (u1 - u2) ^ 2 < (u1 + u2) ^ 2 := by
    have h1a : 3 * (u1 - u2) < u1 + u2 := by nlinarith only [hu1_hi, hu2_lo, hx1.1, hx1.2]
    have h1b : 3 * (u2 - u1) < u1 + u2 := by nlinarith only [hu2_hi, hu1_lo, hx1.1, hx1.2]
    nlinarith only [h1a, h1b]
  have hd4_ub : 3 * d4 < u1 + u2 := by
    set s26 : ℝ := (63504 / 10000 - x2) + (63504 / 10000 - x6)
    set s35 : ℝ := (63504 / 10000 - x3) + (63504 / 10000 - x5)
    set a : ℝ := |x2 - x6|; set b : ℝ := |x3 - x5|
    have ha_nn : 0 ≤ a := abs_nonneg _; have hb_nn : 0 ≤ b := abs_nonneg _
    have ha_le : a ≤ 23504 / 10000 := by rw [abs_le]; constructor <;> linarith
    have hb_le : b ≤ 23504 / 10000 := by rw [abs_le]; constructor <;> linarith
    have ha_s : a ≤ s26 := by rw [abs_le]; dsimp only [s26]; constructor <;> linarith
    have hb_s : b ≤ s35 := by rw [abs_le]; dsimp only [s35]; constructor <;> linarith
    have ha_sq : (x2 - x6) * (x2 - x6) ≤ (23504 / 10000 : ℝ) * a := by
      have : (x2 - x6) * (x2 - x6) = a * a := by rw [show a = |x2 - x6| from rfl, ← sq, ← sq,
        sq_abs]
      nlinarith only [this, ha_nn, ha_le]
    have hb_sq : (x3 - x5) * (x3 - x5) ≤ (23504 / 10000 : ℝ) * b := by
      have : (x3 - x5) * (x3 - x5) = b * b := by rw [show b = |x3 - x5| from rfl, ← sq, ← sq,
        sq_abs]
      nlinarith only [this, hb_nn, hb_le]
    have hcross : 3 * (x5 - x3) * (x2 - x6) ≤ (3 / 2 : ℝ) * ((x3 - x5) * (x3 - x5) + (x2 - x6) * (x2
      - x6)) := by
      nlinarith only [sq_nonneg ((x5 - x3) - (x2 - x6))]
    have hid3 : u1 + u2 - 3 * d4 =
        6 * x1 * x4 + x1 * x1 - x1 * (254016 / 10000 - (s26 + s35)) -
          ((x2 - x6) * (x2 - x6) + (x3 - x5) * (x3 - x5) + 3 * (x5 - x3) * (x2 - x6)) := by
      unfold u1 u2 d4 upsX deltaX4 s26 s35; ring
    have hquad_x1 : (103936 / 10000 : ℝ) ≤ 6 * x1 * x4 + x1 * x1 - (254016 / 10000 : ℝ) * x1 := by
      nlinarith only [hx1.1, hx4.1]
    have hxs : 4 * (s26 + s35) ≤ x1 * (s26 + s35) := by nlinarith only [hx1.1, ha_nn, hb_nn, ha_s,
      hb_s]
    linarith
  have hd4_eq : d4 = (x5 - x3) * (x2 - x6) + x1 * (x2 + x3 + x5 + x6 - x1 - 2 * x4) := by
    unfold d4 deltaX4
    ring
  have hd4_lb : -25 < d4 := by
    have hcr : -(23504 / 10000 : ℝ) * (23504 / 10000) ≤ (x5 - x3) * (x2 - x6) := by
      by_cases h : 0 ≤ x5 - x3 <;> nlinarith only [h, hx5.1, hx5.2, hx3.1, hx3.2, hx2.1, hx2.2,
        hx6.1, hx6.2]
    nlinarith only [hd4_eq, hcr, hx1.1, hx1.2, hx2.1, hx3.1, hx4.2, hx5.1, hx6.1]
  have hd4_sq : 9 * d4 ^ 2 < (u1 + u2) ^ 2 := by
    have hd4_lb2 : -(u1 + u2) < 3 * d4 := by nlinarith only [hu1_lo, hu2_lo, hx1.1, hx1.2, hd4_lb]
    nlinarith only [hd4_ub, hd4_lb2]
  have hu12_gt : 2 * d4 ^ 2 < u1 * u2 := by nlinarith only [hdiff_sq, hd4_sq]
  have hid : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + d4 ^ 2 = u1 * u2 := by
    unfold u1 u2 d4 upsX deltaX deltaX4
    ring
  have hsq_lt : d4 ^ 2 < (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 := by
    have hsqrt_sq : Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 = deltaX x1 x2 x3 x4 x5 x6 :=
      Real.sq_sqrt (le_of_lt hd)
    have hrhs : (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 = 4 * x1 * deltaX x1 x2 x3 x4
      x5 x6 := by
      calc (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2
          = 4 * (y1 * y1) * Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 := by ring
        _ = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by rw [hsqrt_sq]
    linarith
  have hden_pos : 0 < y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) := by
    have hy1_pos : 0 < y1 := by linarith
    have hs : 0 < Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_pos.mpr hd
    positivity
  have hd4_lt : d4 < y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) := by nlinarith only [hsq_lt,
    hden_pos]
  have hd4_gt : -(y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) < d4 := by nlinarith only
    [hsq_lt, hden_pos]
  have hinv_pos : 0 < (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))⁻¹ := inv_pos.mpr hden_pos
  have hmul_inv : y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) *
      (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hden_pos)
  constructor <;> nlinarith only [hd4_lt, hd4_gt, hinv_pos, hmul_inv]

private theorem abs_t_lt_one_252_cyc {x : Fin 6 → ℝ}
    (hb : ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) (k : ℕ) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k;
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
    -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p
      i6)) *
      (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ ∧
    -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
      (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 := by
  have hd_eq : ∀ a b c d e f : ℝ, (a, b, c, d, e, f) = (x 0, x 1, x 2, x 3, x 4, x 5) ∨
      (a, b, c, d, e, f) = (x 1, x 2, x 0, x 4, x 5, x 3) ∨
      (a, b, c, d, e, f) = (x 2, x 0, x 1, x 5, x 3, x 4) →
      deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) = deltaXY x := by
    intro a b c d e f h
    rcases h with h | h | h <;> cases h <;> unfold deltaXY deltaX <;> ring
  match k with
  | 0 =>
    simpa [cycPerm, deltaXY] using abs_t_lt_one_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) hd
  | 1 =>
    have h1 := hd_eq _ _ _ _ _ _ (Or.inr (Or.inl rfl))
    simpa [cycPerm, h1] using abs_t_lt_one_252 (hb 1) (hb 2) (hb 0) (hb 4) (hb 5) (hb 3)
      (by rw [h1]; exact hd)
  | 2 =>
    have h2 := hd_eq _ _ _ _ _ _ (Or.inr (Or.inr rfl))
    simpa [cycPerm, h2] using abs_t_lt_one_252 (hb 2) (hb 0) (hb 1) (hb 5) (hb 3) (hb 4)
      (by rw [h2]; exact hd)
  | _ + 3 => omega

theorem lpDeltaCond_of_sub252 {root : CBox6}
    (hsub : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25) :
    LpDeltaCond root := by
  refine ⟨fun x hx i => by linarith [(hsub x hx i).1], fun x hx => ?_, fun x hx k hk => ?_, fun x hx
    k hk => ?_⟩
  · exact deltaY_pos_252_30_4 (hsub x hx 0) (hsub x hx 1) (hsub x hx 2)
      ⟨(hsub x hx 3).1, by linarith [(hsub x hx 3).2]⟩ (hsub x hx 4) (hsub x hx 5)
  · have hb := hsub x hx
    exact (abs_t_lt_one_252_cyc hb (deltaY_pos_252_30_4 (hb 0) (hb 1) (hb 2)
      ⟨(hb 3).1, by linarith [(hb 3).2]⟩ (hb 4) (hb 5)) k hk).2
  · have hb := hsub x hx
    exact (abs_t_lt_one_252_cyc hb (deltaY_pos_252_30_4 (hb 0) (hb 1) (hb 2)
      ⟨(hb 3).1, by linarith [(hb 3).2]⟩ (hb 4) (hb 5)) k hk).1

theorem t_lt_one_of_d4_ge_neg {d4 y D : ℝ} (hy : 0 < y) (hD : 0 < D) (h : -(y * (Real.sqrt D * 2)) <
  d4) :
    -d4 * (y * (Real.sqrt D * 2))⁻¹ < 1 := by
  have hden : 0 < y * (Real.sqrt D * 2) := by have := Real.sqrt_pos.mpr hD; positivity
  have hinv : 0 < (y * (Real.sqrt D * 2))⁻¹ := inv_pos.mpr hden
  have hmul : y * (Real.sqrt D * 2) * (y * (Real.sqrt D * 2))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt
    hden)
  nlinarith

theorem neg_one_lt_t_of_d4_lt {d4 y D : ℝ} (hy : 0 < y) (hD : 0 < D) (h : d4 < y * (Real.sqrt D *
  2)) :
    -1 < -d4 * (y * (Real.sqrt D * 2))⁻¹ := by
  have hden : 0 < y * (Real.sqrt D * 2) := by have := Real.sqrt_pos.mpr hD; positivity
  have hinv : 0 < (y * (Real.sqrt D * 2))⁻¹ := inv_pos.mpr hden
  have hmul : y * (Real.sqrt D * 2) * (y * (Real.sqrt D * 2))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt
    hden)
  nlinarith

/-! ## 3. `dihY` $V_4$ Symmetry, `taum` $S_3$ Symmetry & Antitone/Linear Monotonicity -/

theorem dihY_sym_wing (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 = dihY y1 y3 y2 y4 y6 y5 :=
  dihY_swap23 y1 y2 y3 y4 y5 y6

theorem dihY_sym_fb (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 = dihY y1 y6 y5 y4 y3 y2 := by
  have hd : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) := by unfold deltaX; ring
  have hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX4 (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) := by unfold deltaX4; ring
  unfold dihY dihXf; rw [hd, hd4]

theorem dihY_sym_both (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 = dihY y1 y5 y6 y4 y2 y3 := by
  rw [dihY_sym_wing, dihY_sym_fb]

/-- $V_4$-reduction for `dihY`: any `(y2, y3, y5, y6)` can be permuted so `y2 ≤ y3, y5, y6`
preserving `dihY` and `y2+y3+y5+y6`. -/
theorem v4_min_dihY {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hsym_wing : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (hsym_fb : ∀ y1 y2 y3 y4 y5 y6, P y1 y6 y5 y4 y3 y2 → P y1 y2 y3 y4 y5 y6)
    (hord : ∀ y1 y2 y3 y4 y5 y6, y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  by_cases h23 : y2 ≤ y3
  · by_cases h25 : y2 ≤ y5
    · by_cases h26 : y2 ≤ y6
      · exact hord y1 y2 y3 y4 y5 y6 h23 h25 h26
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
    · by_cases h56 : y5 ≤ y6
      · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ h56 (by linarith) (by
        linarith)))
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
  · by_cases h35 : y3 ≤ y5
    · by_cases h36 : y3 ≤ y6
      · exact hsym_wing _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) h36 h35)
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
    · by_cases h56 : y5 ≤ y6
      · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ h56 (by linarith) (by
        linarith)))
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))

theorem taum_swap12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y1 y3 y5 y4 y6 := (taum_sym2 y1 y2 y3 y4 y5 y6).1

theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y1 y3 y2 y4 y6 y5 := (taum_sym2 y1 y2 y3 y4 y5 y6).2

theorem taum_cyc (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y3 y1 y5 y6 y4 := by
  rw [taum_swap12, taum_swap23]

theorem taum_cyc2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y3 y1 y2 y6 y4 y5 := by
  rw [taum_cyc, taum_cyc]

theorem s3_sort_taum {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hs12 : ∀ y1 y2 y3 y4 y5 y6, P y2 y1 y3 y5 y4 y6 → P y1 y2 y3 y4 y5 y6)
    (hs23 : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (hord : ∀ y1 y2 y3 y4 y5 y6, y1 ≤ y2 → y2 ≤ y3 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  by_cases h12 : y1 ≤ y2
  · by_cases h23 : y2 ≤ y3
    · exact hord y1 y2 y3 y4 y5 y6 h12 h23
    · by_cases h13 : y1 ≤ y3
      · exact hs23 _ _ _ _ _ _ (hord _ _ _ _ _ _ h13 (le_of_not_ge h23))
      · exact hs23 _ _ _ _ _ _ (hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h13) h12))
  · by_cases h13 : y1 ≤ y3
    · exact hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h12) h13)
    · by_cases h23 : y2 ≤ y3
      · exact hs12 _ _ _ _ _ _ (hs23 _ _ _ _ _ _ (hord _ _ _ _ _ _ h23 (le_of_not_ge h13)))
      · exact hs12 _ _ _ _ _ _ (hs23 _ _ _ _ _ _ (hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge
        h23) (le_of_not_ge h12))))

theorem taumCombo_antiOn_y1_alg (a p q y2 y3 y4 y5 y6 : ℝ)
    (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p)
    (hgeom : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6 ∧
      0 < upsX (c * c) (y2 * y2) (y6 * y6) ∧ 0 < upsX (c * c) (y3 * y3) (y5 * y5))
    (hneg : ∀ c ∈ Set.Icc p q, dirtyDerivSlot 0 a c y2 y3 y4 y5 y6 ≤ 0) :
    AntitoneOn (fun c => taum c y2 y3 y4 y5 y6 + a * dihY c y2 y3 y4 y5 y6) (Set.Icc p q) := by
  have hd : ∀ c ∈ Set.Icc p q,
      HasDerivAt (fun t => taum t y2 y3 y4 y5 y6 + a * dihY t y2 y3 y4 y5 y6)
        (dirtyDerivSlot 0 a c y2 y3 y4 y5 y6) c := fun c hc =>
    taumCombo_hasDerivAt_y1_alg a c y2 y3 y4 y5 y6 (lt_of_lt_of_le hp hc.1) hy2 hy3
      (hgeom c hc).1 (hgeom c hc).2.1 (hgeom c hc).2.2
  exact antitoneOn_of_deriv_nonpos (convex_Icc p q)
    (fun c hc => (hd c hc).continuousAt.continuousWithinAt)
    (fun c hc => (hd c (interior_subset hc)).differentiableAt.differentiableWithinAt)
    (fun c hc => by rw [(hd c (interior_subset hc)).deriv]; exact hneg c (interior_subset hc))

theorem taumCombo_antiOn_y2 (a y1 p q y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy3 : 0 < y3) (hp : 0 < p)
    (hgeom : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 c y3 y4 y5 y6 ∧
      0 < upsX (c * c) (y3 * y3) (y4 * y4) ∧ 0 < upsX (y1 * y1) (c * c) (y6 * y6))
    (hneg : ∀ c ∈ Set.Icc p q, dirtyDerivSlot 1 a y1 c y3 y4 y5 y6 ≤ 0) :
    AntitoneOn (fun c => taum y1 c y3 y4 y5 y6 + a * dihY y1 c y3 y4 y5 y6) (Set.Icc p q) := by
  have hd : ∀ c ∈ Set.Icc p q,
      HasDerivAt (fun t => taum y1 t y3 y4 y5 y6 + a * dihY y1 t y3 y4 y5 y6)
        (dirtyDerivSlot 1 a y1 c y3 y4 y5 y6) c := fun c hc =>
    taumCombo_hasDerivAt_y2_alg a y1 c y3 y4 y5 y6 hy1 (lt_of_lt_of_le hp hc.1) hy3
      (hgeom c hc).1 (hgeom c hc).2.1 (hgeom c hc).2.2
  exact antitoneOn_of_deriv_nonpos (convex_Icc p q)
    (fun c hc => (hd c hc).continuousAt.continuousWithinAt)
    (fun c hc => (hd c (interior_subset hc)).differentiableAt.differentiableWithinAt)
    (fun c hc => by rw [(hd c (interior_subset hc)).deriv]; exact hneg c (interior_subset hc))

theorem taumLin_monoOn_y5 (cLin y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p)
    (hgeom : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 c y6 ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hpos : ∀ c ∈ Set.Icc p q, 0 ≤ cleanDerivLinTarget 1 false cLin 0 (vec6 y1 y2 y3 y4 c y6)) :
    MonotoneOn (fun c => taum y1 y2 y3 y4 c y6 + cLin * c) (Set.Icc p q) := by
  have hd : ∀ c ∈ Set.Icc p q,
      HasDerivAt (fun t => taum y1 y2 y3 y4 t y6 + cLin * t)
        (c * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 c y6 y4 /
          (y3 * y1 * upsX (y3 * y3) (y1 * y1) (c * c) * Real.sqrt (deltaY y2 y3 y1 c y6 y4)) + cLin)
            c := by
    intro c hc
    have hD : deltaY y2 y3 y1 c y6 y4 = deltaY y1 y2 y3 y4 c y6 := by unfold deltaY deltaX; ring
    have hU : upsX (y3 * y3) (y1 * y1) (c * c) = upsX (y1 * y1) (y3 * y3) (c * c) := by
      unfold upsX
      ring
    have h1 := taumCombo_hasDerivAt_y4_M 0 y2 y3 y1 c y6 y4 hy2 hy3 hy1 (lt_of_lt_of_le hp hc.1)
      (by rw [hD]; exact (hgeom c hc).1) (by rw [hU]; exact (hgeom c hc).2)
    have h1' : HasDerivAt (fun t => taum y1 y2 y3 y4 t y6)
        (c * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 c y6 y4 /
          (y3 * y1 * upsX (y3 * y3) (y1 * y1) (c * c) * Real.sqrt (deltaY y2 y3 y1 c y6 y4))) c :=
            by
      have heq : (fun t => taum y1 y2 y3 y4 t y6) = (fun t => taum y2 y3 y1 t y6 y4 + 0 * dihY y2 y3
        y1 t y6 y4) := by
        funext t; rw [zero_mul, add_zero, taum_cyc]
      rw [heq]; simpa using h1
    have h2 : HasDerivAt (fun t => cLin * t) cLin c := by
      simpa using (hasDerivAt_id c).const_mul cLin
    exact h1'.add h2
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun c hc => (hd c hc).continuousAt.continuousWithinAt)
    (fun c hc => (hd c (interior_subset hc)).differentiableAt.differentiableWithinAt)
    (fun c hc => ?_)
  have hcI := interior_subset hc
  rw [(hd c hcI).deriv]
  have hp_c := hpos c hcI
  simp only [cleanDerivLinTarget, cleanDerivLinCore, Bool.false_eq_true, ↓reduceIte, vec6, add_zero]
    at hp_c
  dsimp only [Fin.val_one] at hp_c
  have hc_pos : 0 < c := lt_of_lt_of_le hp hcI.1
  have hD : deltaY y2 y3 y1 c y6 y4 = deltaY y1 y2 y3 y4 c y6 := by unfold deltaY deltaX; ring
  have hU : upsX (y3 * y3) (y1 * y1) (c * c) = upsX (y1 * y1) (y3 * y3) (c * c) := by
    unfold upsX
    ring
  have hD_pos : 0 < deltaY y2 y3 y1 c y6 y4 := by rw [hD]; exact (hgeom c hcI).1
  have hU_pos : 0 < upsX (y3 * y3) (y1 * y1) (c * c) := by rw [hU]; exact (hgeom c hcI).2
  have hden : 0 < y3 * y1 * upsX (y3 * y3) (y1 * y1) (c * c) * Real.sqrt (deltaY y2 y3 y1 c y6 y4)
    := by
    have := Real.sqrt_pos.mpr hD_pos; positivity
  rw [div_add' _ _ _ (ne_of_gt hden)]
  refine div_nonneg ?_ (le_of_lt hden)
  by_cases hc0 : cLin = 0
  · subst hc0; simp only [↓reduceIte] at hp_c; simp only [zero_mul, add_zero]
    exact mul_nonneg (le_of_lt hc_pos) hp_c
  · simp only [hc0, ↓reduceIte] at hp_c; linarith

/-! ## 4. `Dm` 32-Corner Positivity & `checkC1MuDmPos` for `C1_std6_c171` -/

/-- Polynomial form of the dihedral monotonicity condition in squared lengths. -/
def dmPoly (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 * (x4 * x4 - (x2 - x3) * (x2 - x3)) -
    x2 * (x1 + x3 - x5) * (x1 + x3 - x5) -
    x3 * (x1 + x2 - x6) * (x1 + x2 - x6) +
    (x2 + x3) * ((x1 + x3 - x5) * (x1 + x2 - x6))

/-- Dihedral monotonicity polynomial after the edge permutation for the specified slot. -/
def dmPolySlot (slot : Fin 3) (x : Fin 6 → ℝ) : ℝ :=
  match slot.val with
  | 0 => dmPoly (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  | 1 => dmPoly (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
  | _ => dmPoly (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)

private theorem quad_concave_min {a b c x l u : ℝ} (ha : a ≤ 0) (hl : l ≤ x) (hu : x ≤ u)
    (hlo : 0 < a * l * l + b * l + c) (hhi : 0 < a * u * u + b * u + c) :
    0 < a * x * x + b * x + c := by
  have h1 : 0 ≤ (u - x) * (x - l) := mul_nonneg (by linarith) (by linarith)
  by_cases hlu : l = u
  · subst hlu; have : x = l := le_antisymm hu hl; subst this; exact hlo
  · have hpos : 0 < u - l := lt_of_le_of_ne (by linarith) (fun h => hlu (by linarith))
    have hid : (u - l) * (a * x * x + b * x + c) =
        (u - x) * (a * l * l + b * l + c) + (x - l) * (a * u * u + b * u + c) +
          (-a) * (u - l) * ((u - x) * (x - l)) := by ring
    have hrhs : 0 < (u - x) * (a * l * l + b * l + c) + (x - l) * (a * u * u + b * u + c) +
        (-a) * (u - l) * ((u - x) * (x - l)) := by
      have t3 : 0 ≤ (-a) * (u - l) * ((u - x) * (x - l)) :=
        mul_nonneg (mul_nonneg (by linarith) (le_of_lt hpos)) h1
      by_cases hx : x = l
      · subst hx; nlinarith
      · have hxl : 0 < x - l := lt_of_le_of_ne (by linarith) (fun h => hx (by linarith))
        have t1 : 0 ≤ (u - x) * (a * l * l + b * l + c) := mul_nonneg (by linarith) (le_of_lt hlo)
        have t2 : 0 < (x - l) * (a * u * u + b * u + c) := mul_pos hxl hhi
        linarith
    nlinarith

theorem dmPoly_pos_of_corners {x1 x2 x3 x4 x5 x6 l1 u1 l2 u2 l3 u3 l4 l5 u5 l6 u6 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (h1 : l1 ≤ x1 ∧ x1 ≤ u1) (h2 : l2 ≤ x2 ∧ x2 ≤ u2) (h3 : l3 ≤ x3 ∧ x3 ≤ u3)
    (h4 : l4 ≤ x4) (h5 : l5 ≤ x5 ∧ x5 ≤ u5) (h6 : l6 ≤ x6 ∧ x6 ≤ u6)
    (hcor : ∀ a1 ∈ ({l1, u1} : Set ℝ), ∀ a2 ∈ ({l2, u2} : Set ℝ), ∀ a3 ∈ ({l3, u3} : Set ℝ),
      ∀ a5 ∈ ({l5, u5} : Set ℝ), ∀ a6 ∈ ({l6, u6} : Set ℝ), 0 < dmPoly a1 a2 a3 l4 a5 a6) :
    0 < dmPoly x1 x2 x3 x4 x5 x6 := by
  have hmono4 : dmPoly x1 x2 x3 l4 x5 x6 ≤ dmPoly x1 x2 x3 x4 x5 x6 := by
    have hid : dmPoly x1 x2 x3 x4 x5 x6 - dmPoly x1 x2 x3 l4 x5 x6 = x1 * (x4 - l4) * (x4 + l4) :=
      by
      unfold dmPoly; ring
    have : 0 ≤ x1 * (x4 - l4) * (x4 + l4) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  suffices h0 : 0 < dmPoly x1 x2 x3 l4 x5 x6 from lt_of_lt_of_le h0 hmono4
  -- Step 6: concave in x6 (leading coeff -x3 ≤ 0)
  have step6 : ∀ a1 ∈ ({l1, u1} : Set ℝ), ∀ a2 ∈ ({l2, u2} : Set ℝ), ∀ a3 ∈ ({l3, u3} : Set ℝ),
      ∀ a5 ∈ ({l5, u5} : Set ℝ), 0 < dmPoly a1 a2 a3 l4 a5 x6 := by
    intro a1 ha1 a2 ha2 a3 ha3 a5 ha5
    have ha3_nn : 0 ≤ a3 := by rcases ha3 with rfl | rfl <;> linarith
    have heq : ∀ t, dmPoly a1 a2 a3 l4 a5 t = (-a3) * t * t +
        (2 * a3 * (a1 + a2) - (a2 + a3) * (a1 + a3 - a5)) * t +
        (a1 * (l4 * l4 - (a2 - a3) * (a2 - a3)) - a2 * (a1 + a3 - a5) ^ 2 -
          a3 * (a1 + a2) ^ 2 + (a2 + a3) * (a1 + a3 - a5) * (a1 + a2)) := fun t => by
      unfold dmPoly
      ring
    rw [heq]; exact quad_concave_min (by linarith) h6.1 h6.2
      (by rw [← heq]; exact hcor a1 ha1 a2 ha2 a3 ha3 a5 ha5 l6 (Or.inl rfl))
      (by rw [← heq]; exact hcor a1 ha1 a2 ha2 a3 ha3 a5 ha5 u6 (Or.inr rfl))
  -- Step 5: concave in x5 (leading coeff -x2 ≤ 0)
  have step5 : ∀ a1 ∈ ({l1, u1} : Set ℝ), ∀ a2 ∈ ({l2, u2} : Set ℝ), ∀ a3 ∈ ({l3, u3} : Set ℝ),
      0 < dmPoly a1 a2 a3 l4 x5 x6 := by
    intro a1 ha1 a2 ha2 a3 ha3
    have ha2_nn : 0 ≤ a2 := by rcases ha2 with rfl | rfl <;> linarith
    have heq : ∀ t, dmPoly a1 a2 a3 l4 t x6 = (-a2) * t * t +
        (2 * a2 * (a1 + a3) - (a2 + a3) * (a1 + a2 - x6)) * t +
        (a1 * (l4 * l4 - (a2 - a3) * (a2 - a3)) - a2 * (a1 + a3) ^ 2 -
          a3 * (a1 + a2 - x6) ^ 2 + (a2 + a3) * (a1 + a3) * (a1 + a2 - x6)) := fun t => by
      unfold dmPoly
      ring
    rw [heq]; exact quad_concave_min (by linarith) h5.1 h5.2
      (by rw [← heq]; exact step6 a1 ha1 a2 ha2 a3 ha3 l5 (Or.inl rfl))
      (by rw [← heq]; exact step6 a1 ha1 a2 ha2 a3 ha3 u5 (Or.inr rfl))
  -- Step 3: concave in x3 (leading coeff -x6 ≤ 0)
  have step3 : ∀ a1 ∈ ({l1, u1} : Set ℝ), ∀ a2 ∈ ({l2, u2} : Set ℝ),
      0 < dmPoly a1 a2 x3 l4 x5 x6 := by
    intro a1 ha1 a2 ha2
    have heq : ∀ t, dmPoly a1 a2 t l4 x5 x6 = (-x6) * t * t +
        (-a1 * x5 + a1 * x6 + a2 * x5 + a2 * x6 + x5 * x6 - x6 * x6) * t +
        (a1 * a2 * x5 - a1 * a2 * x6 + a1 * (l4 * l4) - a2 * a2 * x5 - a2 * (x5 * x5) + a2 * x5 *
          x6) := fun t => by
      unfold dmPoly; ring
    rw [heq]; exact quad_concave_min (by linarith) h3.1 h3.2
      (by rw [← heq]; exact step5 a1 ha1 a2 ha2 l3 (Or.inl rfl))
      (by rw [← heq]; exact step5 a1 ha1 a2 ha2 u3 (Or.inr rfl))
  -- Step 2: concave in x2 (leading coeff -x5 ≤ 0)
  have step2 : ∀ a1 ∈ ({l1, u1} : Set ℝ), 0 < dmPoly a1 x2 x3 l4 x5 x6 := by
    intro a1 ha1
    have heq : ∀ t, dmPoly a1 t x3 l4 x5 x6 = (-x5) * t * t +
        (a1 * x5 - a1 * x6 + x3 * x5 + x3 * x6 - x5 * x5 + x5 * x6) * t +
        (-a1 * x3 * x5 + a1 * x3 * x6 + a1 * (l4 * l4) - x3 * x3 * x6 + x3 * x5 * x6 - x3 * (x6 *
          x6)) := fun t => by
      unfold dmPoly; ring
    rw [heq]; exact quad_concave_min (by linarith) h2.1 h2.2
      (by rw [← heq]; exact step3 a1 ha1 l2 (Or.inl rfl))
      (by rw [← heq]; exact step3 a1 ha1 u2 (Or.inr rfl))
  -- Step 1: linear in x1!
  have heq1 : ∀ t, dmPoly t x2 x3 l4 x5 x6 = 0 * t * t +
      (l4 * l4 - (x2 - x3) * (x2 - x3) - 2 * x2 * (x3 - x5) - 2 * x3 * (x2 - x6) +
        (x2 + x3) * (x3 - x5 + x2 - x6)) * t +
      (-x2 * (x3 - x5) ^ 2 - x3 * (x2 - x6) ^ 2 + (x2 + x3) * (x3 - x5) * (x2 - x6)) := fun t => by
    unfold dmPoly; ring
  rw [heq1]; exact quad_concave_min (le_refl 0) h1.1 h1.2
    (by rw [← heq1]; exact step2 l1 (Or.inl rfl))
    (by rw [← heq1]; exact step2 u1 (Or.inr rfl))

/-- Exact rational 32-corner check for `dmPolySlot` on a `CBox6` (pure `Init`/`QR`, runs in `by
decide +kernel`). -/
def dmPolyQ (x1 x2 x3 x4 x5 x6 : ℚ) : ℚ :=
  x1 * (x4 * x4 - (x2 - x3) * (x2 - x3)) -
    x2 * (x1 + x3 - x5) * (x1 + x3 - x5) -
    x3 * (x1 + x2 - x6) * (x1 + x2 - x6) +
    (x2 + x3) * ((x1 + x3 - x5) * (x1 + x2 - x6))

/-- Check positivity of the selected dihedral monotonicity polynomial at box corners. -/
def dmSlotCornersOkB (slot : Fin 3) (b : CBox6) : Bool :=
  let (i1, i2, i3, i4, i5, i6) : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
    match slot.val with
    | 0 => (0, 1, 2, 3, 4, 5)
    | 1 => (1, 2, 0, 4, 5, 3)
    | _ => (2, 0, 1, 5, 3, 4)
  let nonneg := (QR.le ⟨0, 0⟩ (b.lo i1)) && (QR.le ⟨0, 0⟩ (b.lo i2)) && (QR.le ⟨0, 0⟩ (b.lo i3)) &&
                (QR.le ⟨0, 0⟩ (b.lo i4)) && (QR.le ⟨0, 0⟩ (b.lo i5)) && (QR.le ⟨0, 0⟩ (b.lo i6))
  let sq (q : QR) : ℚ := let v := qrToQ q; v * v
  let l1 := sq (b.lo i1); let u1 := sq (b.hi i1)
  let l2 := sq (b.lo i2); let u2 := sq (b.hi i2)
  let l3 := sq (b.lo i3); let u3 := sq (b.hi i3)
  let l4 := sq (b.lo i4)
  let l5 := sq (b.lo i5); let u5 := sq (b.hi i5)
  let l6 := sq (b.lo i6); let u6 := sq (b.hi i6)
  nonneg &&
  ([l1, u1].all fun a1 =>
    [l2, u2].all fun a2 =>
      [l3, u3].all fun a3 =>
        [l5, u5].all fun a5 =>
          [l6, u6].all fun a6 => decide ((0 : ℚ) < dmPolyQ a1 a2 a3 l4 a5 a6))

theorem dmSlotCornersOkB_sound (slot : Fin 3) (b : CBox6) (hok : dmSlotCornersOkB slot b = true) :
    ∀ x, (tBox b).mem x → 0 < dmPolySlot slot x := by
  intro x hx
  have hcast : ∀ a1 a2 a3 a4 a5 a6 : ℚ, ((dmPolyQ a1 a2 a3 a4 a5 a6 : ℚ) : ℝ) =
      dmPoly (a1 : ℝ) (a2 : ℝ) (a3 : ℝ) (a4 : ℝ) (a5 : ℝ) (a6 : ℝ) := fun _ _ _ _ _ _ => by
    unfold dmPolyQ dmPoly; push_cast; ring
  have hq0 : ∀ q : QR, QR.le ⟨0, 0⟩ q = true → (0 : ℝ) ≤ (qrToQ q : ℝ) := fun q h => by
    have hq : qrToQ ⟨0, 0⟩ ≤ qrToQ q := (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (h)
    have hz : qrToQ ⟨0, 0⟩ = 0 := by simp only [qrToQ_def]; norm_num
    rw [hz] at hq; exact_mod_cast hq
  have hsq : ∀ (i : Fin 6), QR.le ⟨0, 0⟩ (b.lo i) = true →
      ((qrToQ (b.lo i) * qrToQ (b.lo i) : ℚ) : ℝ) ≤ x i * x i ∧
      x i * x i ≤ ((qrToQ (b.hi i) * qrToQ (b.hi i) : ℚ) : ℝ) := fun i hnn => by
    have h0 := hq0 (b.lo i) hnn
    have hm : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
    rw [Rat.cast_mul, Rat.cast_mul]
    constructor <;> nlinarith [hm.1, hm.2, h0]
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6),
      (QR.le ⟨0, 0⟩ (b.lo i1) && QR.le ⟨0, 0⟩ (b.lo i2) && QR.le ⟨0, 0⟩ (b.lo i3) &&
       QR.le ⟨0, 0⟩ (b.lo i4) && QR.le ⟨0, 0⟩ (b.lo i5) && QR.le ⟨0, 0⟩ (b.lo i6)) = true →
      ([qrToQ (b.lo i1) * qrToQ (b.lo i1), qrToQ (b.hi i1) * qrToQ (b.hi i1)].all fun a1 =>
        [qrToQ (b.lo i2) * qrToQ (b.lo i2), qrToQ (b.hi i2) * qrToQ (b.hi i2)].all fun a2 =>
          [qrToQ (b.lo i3) * qrToQ (b.lo i3), qrToQ (b.hi i3) * qrToQ (b.hi i3)].all fun a3 =>
            [qrToQ (b.lo i5) * qrToQ (b.lo i5), qrToQ (b.hi i5) * qrToQ (b.hi i5)].all fun a5 =>
              [qrToQ (b.lo i6) * qrToQ (b.lo i6), qrToQ (b.hi i6) * qrToQ (b.hi i6)].all fun a6 =>
                decide ((0 : ℚ) < dmPolyQ a1 a2 a3 (qrToQ (b.lo i4) * qrToQ (b.lo i4)) a5 a6)) =
                  true →
      0 < dmPoly (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x i5) (x i6 * x i6)
        := by
    intro i1 i2 i3 i4 i5 i6 hnn hall
    simp only [Bool.and_eq_true] at hnn
    have hb1 := hsq i1 hnn.1.1.1.1.1; have hb2 := hsq i2 hnn.1.1.1.1.2
    have hb3 := hsq i3 hnn.1.1.1.2; have hb4 := hsq i4 hnn.1.1.2
    have hb5 := hsq i5 hnn.1.2; have hb6 := hsq i6 hnn.2
    refine dmPoly_pos_of_corners
      (by push_cast; exact mul_self_nonneg _) (by push_cast; exact mul_self_nonneg _)
      (by push_cast; exact mul_self_nonneg _) (by push_cast; exact mul_self_nonneg _)
      (by push_cast; exact mul_self_nonneg _) (by push_cast; exact mul_self_nonneg _)
      hb1 hb2 hb3 hb4.1 hb5 hb6 ?_
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    have hmem : ∀ {p q : ℚ} {r : ℝ}, r ∈ ({(p : ℝ), (q : ℝ)} : Set ℝ) → ∃ z : ℚ, z ∈ [p, q] ∧ r = (z
      : ℝ) := by
      intro p q r hr; rcases hr with rfl | rfl
      · exact ⟨p, by simp, rfl⟩
      · exact ⟨q, by simp, rfl⟩
    intro a1 ha1 a2 ha2 a3 ha3 a5 ha5 a6 ha6
    obtain ⟨z1, hz1, rfl⟩ := hmem ha1; obtain ⟨z2, hz2, rfl⟩ := hmem ha2
    obtain ⟨z3, hz3, rfl⟩ := hmem ha3; obtain ⟨z5, hz5, rfl⟩ := hmem ha5
    obtain ⟨z6, hz6, rfl⟩ := hmem ha6
    rw [← hcast]; exact_mod_cast hall z1 hz1 z2 hz2 z3 hz3 z5 hz5 z6 hz6
  unfold dmSlotCornersOkB at hok
  fin_cases slot
  · dsimp only [Fin.val_zero] at hok; rw [Bool.and_eq_true] at hok
    simpa [dmPolySlot] using hstep 0 1 2 3 4 5 hok.1 hok.2
  · dsimp only [Fin.val_one] at hok; rw [Bool.and_eq_true] at hok
    simpa [dmPolySlot] using hstep 1 2 0 4 5 3 hok.1 hok.2
  · dsimp only [Fin.val_two] at hok; rw [Bool.and_eq_true] at hok
    simpa [dmPolySlot] using hstep 2 0 1 5 3 4 hok.1 hok.2

/-- Tree checker verifying `dmPolySlot s > 0` on every `mkMuNodes` leaf of a `disj` tree
(`C1_std6_c171`). -/
def checkTreeMuDmPos (muSlotOfDag : Nat → Option (Fin 3)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .disj d _ =>
      match muSlotOfDag d with
      | some s => dmSlotCornersOkB s cur
      | none => true
  | cur, .bisect dim cut l r =>
      checkTreeMuDmPos muSlotOfDag (boxSplitLeft cur dim cut) l &&
      checkTreeMuDmPos muSlotOfDag (boxSplitRight cur dim cut) r
  | _, .symPrune _ _ => true
  | _, .guardPrune => true
  | _, _ => false

theorem checkLpTreeFlat56_sound_muDm
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (muSlotOfDag : Nat → Option (Fin 3))
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List QR → List (NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → ff x = F x))) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeFlat56 mkDags none symPairs cur tree = true →
      checkTreeMuDmPos muSlotOfDag cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
        ∃ d F, Fs[d]? = some F ∧ 0 < F x ∧ (∀ s, muSlotOfDag d = some s → 0 < dmPolySlot s x) := by
  intro tree
  induction tree with
  | disj d leaf =>
    intro sp cur hsub hchk hdm x hx hsp
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[d]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      have hdlt : d < mkDags.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmk; cases hmk
      have hdF : d < Fs.length := by omega
      have hF : Fs[d]? = some Fs[d] := List.getElem?_eq_getElem hdF
      have hchk1 : checkLpTreeFlat56 [mk] none sp cur leaf = true := by
        rw [hmk] at hchk
        cases leaf with
        | k2t t s => simpa [checkLpTreeFlat56] using hchk
        | quad t s => simpa [checkLpTreeFlat56] using hchk
        | dualChol t s lam => simpa [checkLpTreeFlat56] using hchk
        | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
          guardPrune =>
          simp [checkLpLeafFlat56] at hchk
      obtain ⟨hvoc, hev⟩ := hspec d mk Fs[d] hmk hF
      have hpos : 0 < Fs[d] x := by
        have h1 := checkLpTreeFlat56_sound [mk] [Fs[d]] none root rfl
          (fun i m G hm hG => by
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hG
              subst hm
              subst hG
              exact ⟨hvoc, hev⟩
            | succ _ => simp at hm)
          leaf sp cur hsub hchk1 x hx hsp trivial
        rcases h1 with ⟨G, hGmem, hGpos⟩
        simp only [List.mem_singleton] at hGmem
        subst hGmem
        exact hGpos
      refine ⟨d, Fs[d], hF, hpos, fun s hs => ?_⟩
      simp only [checkTreeMuDmPos, hs] at hdm
      exact dmSlotCornersOkB_sound s cur hdm x hx
  | bisect dim cut l r ihl ihr =>
    intro sp cur hsub hchk hdm x hx hsp
    simp only [checkLpTreeFlat56, Bool.and_eq_true] at hchk
    simp only [checkTreeMuDmPos, Bool.and_eq_true] at hdm
    have hcl : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (hchk.1.1.1)
    have hcr : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp (hchk.1.1.2)
    have hsubL : ∀ z, (tBox (boxSplitLeft cur dim cut)).mem z → (tBox root).mem z := fun z hz =>
      hsub z fun i => by
        have hi := hz i
        by_cases h : i = dim <;> simp only [tBox, boxSplitLeft, h, ↓reduceIte] at hi ⊢
        · exact ⟨hi.1, le_trans hi.2 hcr⟩
        · exact hi
    have hsubR : ∀ z, (tBox (boxSplitRight cur dim cut)).mem z → (tBox root).mem z := fun z hz =>
      hsub z fun i => by
        have hi := hz i
        by_cases h : i = dim <;> simp only [tBox, boxSplitRight, h, ↓reduceIte] at hi ⊢
        · exact ⟨le_trans hcl hi.1, hi.2⟩
        · exact hi
    by_cases hxc : x dim ≤ (qrToQ cut : ℝ)
    · refine ihl sp (boxSplitLeft cur dim cut) hsubL hchk.1.2 hdm.1 x (fun i => ?_) hsp
      by_cases h : i = dim <;> simp only [tBox, boxSplitLeft, h, ↓reduceIte]
      · subst h; exact ⟨(hx _).1, hxc⟩
      · exact hx i
    · refine ihr sp (boxSplitRight cur dim cut) hsubR hchk.2 hdm.2 x (fun i => ?_) hsp
      by_cases h : i = dim <;> simp only [tBox, boxSplitRight, h, ↓reduceIte]
      · subst h; exact ⟨le_of_not_ge hxc, (hx _).2⟩
      · exact hx i
  | symPrune a b =>
    intro sp cur _ hchk _ x hx hsp
    simp only [checkLpTreeFlat56, Bool.and_eq_true] at hchk
    have hlt : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_lt _ _).mp (hchk.2)
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hchk.1
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hab := hsp p hp_mem
    rw [ha, hb] at hab
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro _ _ _ hchk; simp [checkLpTreeFlat56] at hchk
  | k2t _ _ | quad _ _ | dualChol _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ =>
    intro _ _ _ _ hdm; simp [checkTreeMuDmPos] at hdm

theorem checkLpTreeOK_sound_muDm
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (muSlotOfDag : Nat → Option (Fin 3))
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List QR → List (NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → ff x = F x)))
    (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : CheckLpTreeOK mkDags none symPairs cur tree)
    (hdm : checkTreeMuDmPos muSlotOfDag cur tree = true) :
    ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      ∃ d F, Fs[d]? = some F ∧ 0 < F x ∧ (∀ s, muSlotOfDag d = some s → 0 < dmPolySlot s x) :=
  checkLpTreeFlat56_sound_muDm mkDags Fs muSlotOfDag root hlen hspec tree symPairs cur hsub hchk hdm

/-! ## 5. Reusable Single-DAG Adapter Specs (for Multi-DAG `checkLpTreeFlat56_sound`) -/

theorem spec_cleanDerivLin (slot : Fin 3) (negate : Bool) (cLin aDih : QR) (hcne : cLin.n ≠ 0) (root
  : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts → nd.op ≤ 7 ∨
      nd.op = 11) ∧
    (∀ tags sqrts, mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts) [] = some
        (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = cleanDerivLinTarget slot negate (qrToQ cLin : ℝ) (qrToQ
          aDih : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkCleanDerivLinAdapter at h
    match sqrts with
    | [] => simp [hnz] at h
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte] at h
      unfold mkCleanDerivLinNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot aDih nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · cases negate
        · simp at h
        · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkCleanDerivLinAdapter at hne ⊢
    match sqrts with
    | [] => simp [hnz] at hne
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte]
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3 hcne
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne

theorem spec_pureConc (slot : Fin 3) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkPureConcAdapter slot tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkPureConcAdapter slot tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkPureConcAdapter slot tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = pureConcTarget slot x)) := by
  refine ⟨?_, ?_⟩
  · intro _ _ nd h; unfold mkPureConcAdapter mkPureConcNodes at h; dsimp only at h
    simp only [List.mem_append] at h
    rcases h with ((((h | h) | h) | h) | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
    · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkPureConcNodes slot
    exact ⟨ff, fs, hf, fun x _ => hff x⟩

theorem spec_mu (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkMuAdapter slot cLin tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkMuAdapter slot cLin tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkMuAdapter slot cLin tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = muTarget slot (qrToQ cLin : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkMuAdapter at h
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkMuNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl
        <;> simp
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkMuAdapter at hne ⊢
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    match sqrts with
    | [s0, s1, s2, s3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkMuNodes slot cLin s0 s1 s2 s3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

theorem spec_uy2 (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkUy2Adapter slot cLin tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkUy2Adapter slot cLin tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkUy2Adapter slot cLin tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = uy2Target slot (qrToQ cLin : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkUy2Adapter at h
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkUy2Nodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkUy2Adapter at hne ⊢
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    match sqrts with
    | [s0, s1, s2, s3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkUy2Nodes slot cLin s0 s1 s2 s3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

/-- `c-monotonicity` of `muCore` whenever `dmPoly > 0` and `c0 ≤ c` (`c0 ≠ 0`, `c ≠ 0`):
if `0 < muCore c0 ...` and `0 < dmPoly ...`, then `0 < muCore c ...`! -/
theorem muCore_pos_of_le {c0 c y1 y2 y3 y4 y5 y6 : ℝ}
    (hc0 : c0 ≠ 0) (hc : c ≠ 0) (hle : c0 ≤ c)
    (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hD : 0 < deltaY y1 y2 y3 y4 y5 y6) (hu : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hdm : 0 < dmPoly (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hmu : 0 < muCore c0 y1 y2 y3 y4 y5 y6) :
    0 < muCore c y1 y2 y3 y4 y5 y6 := by
  unfold muCore at hmu ⊢
  simp only [hc0, hc, ↓reduceIte] at hmu ⊢
  have hu_eq : 4 * (y2 * y2 * (y3 * y3)) - (y2 * y2 + y3 * y3 - y4 * y4) * (y2 * y2 + y3 * y3 - y4 *
    y4) =
      upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
  have hdm_eq : y1 * y1 * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) -
      y2 * y2 * ((y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y3 * y3 - y5 * y5)) -
      y3 * y3 * ((y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y2 * y2 - y6 * y6)) +
      (y2 * y2 + y3 * y3) * ((y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y2 * y2 - y6 * y6)) =
      dmPoly (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by unfold dmPoly; ring
  have hfac_pos : 0 < (y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4)) *
      (dmPoly (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        (y4 * (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))⁻¹) := by
    have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hD
    positivity
  rw [hu_eq, hdm_eq] at hmu ⊢
  exact lt_of_lt_of_le hmu (by
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hfac_pos)
    linarith)

/-! ## 6. Generic CosElim Closure Helpers (`dihY`, `dih2Y`, `dih3Y`) -/

theorem dihSlot_of_cosElim {y1 y2 y3 y4 y5 y6 Lc0 rem : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 3) (negSign : Bool)
    (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu3 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hL_lo : 0 < Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i)
    (hL_hi : Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i < Real.pi)
    (hrem : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ^ 13 / 6227020800 ≤
      rem)
    (hpos : 0 < cosElimTarget slot negSign Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    let L := Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i
    let d := match slot.val with
      | 0 => dihY y1 y2 y3 y4 y5 y6
      | 1 => dih2Y y1 y2 y3 y4 y5 y6
      | _ => dih3Y y1 y2 y3 y4 y5 y6
    if negSign then d < L else L < d := by
  set x := vec6 y1 y2 y3 y4 y5 y6
  set L := Lc0 + ∑ i : Fin 6, x i * Ly i
  have hd2 : 0 < deltaY y2 y1 y3 y5 y4 y6 := by
    have : deltaY y2 y1 y3 y5 y4 y6 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    have : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
    have : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
      unfold upsX
      ring
    rwa [this]
  have hu315 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5) := by
    have : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
      unfold upsX
      ring
    rwa [this]
  have hu324 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) := by
    have : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
      unfold upsX
      ring
    rwa [this]
  fin_cases slot <;> cases negSign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact dihY_gt_of_cosElim h1 hd hu1 hu2 hL_lo.le hL_hi.le hrem (by simpa [cosElimTarget, x, vec6,
      L] using hpos)
  · simp only [↓reduceIte]
    exact dihY_lt_of_cosElim h1 hd hu1 hu2 hL_lo.le hL_hi.le hrem (by simpa [cosElimTarget, x, vec6,
      L] using hpos)
  · simp only [Bool.false_eq_true, ↓reduceIte, dih2Y]
    exact dihY_gt_of_cosElim h2 hd2 hu216 hu3 hL_lo.le hL_hi.le hrem (by simpa [cosElimTarget, x,
      vec6, L] using hpos)
  · simp only [↓reduceIte, dih2Y]
    exact dihY_lt_of_cosElim h2 hd2 hu216 hu3 hL_lo.le hL_hi.le hrem (by simpa [cosElimTarget, x,
      vec6, L] using hpos)
  · simp only [Bool.false_eq_true, ↓reduceIte, dih3Y]
    exact dihY_gt_of_cosElim h3 hd3 hu315 hu324 hL_lo.le hL_hi.le hrem (by simpa [cosElimTarget, x,
      vec6, L] using hpos)
  · simp only [↓reduceIte, dih3Y]
    exact dihY_lt_of_cosElim h3 hd3 hu315 hu324 hL_lo.le hL_hi.le hrem (by simpa [cosElimTarget, x,
      vec6, L] using hpos)

/-- Compact box wrapper around `dihSlot_of_cosElim` for `[2, 2.52]^3 × [2, 3] × [2, 2.52]^2`! -/
theorem dihSlot_of_cosElim_box {y1 y2 y3 y4 y5 y6 Lc0 rem M_up : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 3) (neg : Bool)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 3) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hL_lo : 0 < Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hL_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) < 3141592
      / 1000000)
    (hM_lo : 3141593 / 2000000 - M_up ≤ Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 *
      Ly 4 + y6 * Ly 5))
    (hM_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤ 3141592
      / 2000000 + M_up)
    (hrem : M_up ^ 13 / 6227020800 ≤ rem)
    (hpos : 0 < cosElimTarget slot neg Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    if neg then
      (match slot.val with
      | 0 => dihY y1 y2 y3 y4 y5 y6
      | 1 => dih2Y y1 y2 y3 y4 y5 y6
      | _ => dih3Y y1 y2 y3 y4 y5 y6) <
        Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5)
    else
      Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) <
        (match slot.val with
        | 0 => dihY y1 y2 y3 y4 y5 y6
        | 1 => dih2Y y1 y2 y3 y4 y5 y6
        | _ => dih3Y y1 y2 y3 y4 y5 y6) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have hpi := Real.pi_gt_d6
    norm_num at hpi ⊢
    linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have hpi := Real.pi_lt_d6
    norm_num at hpi ⊢
    linarith
  have hsum : ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i =
      y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5 := by simp only
        [Fin.sum_univ_six, vec6]
  have hL_abs : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ≤ M_up := by
    rw [hsum, abs_le]; constructor <;> linarith
  have hrem_ok : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ^ 13 /
    6227020800 ≤ rem := by
    have := pow_le_pow_left₀ (abs_nonneg _) hL_abs 13; linarith
  have hres := dihSlot_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    slot neg
    (by linarith) (by linarith) (by linarith) (deltaY_pos_252_30_4 h1 h2 h3 h4 h5 h6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by
      linarith))
    (by rw [hsum]; linarith) (by rw [hsum]; linarith) hrem_ok hpos
  rwa [hsum] at hres

/-! ## 7. Simplex Segment 1D Strict Concavity (for `nliLp_7761782916`) -/

private theorem hasDerivAt_deltaX4_456 {x1 x2 x3 t f4' f5' f6' : ℝ} {f4 f5 f6 : ℝ → ℝ}
    (hf4 : HasDerivAt f4 f4' t) (hf5 : HasDerivAt f5 f5' t) (hf6 : HasDerivAt f6 f6' t) :
    HasDerivAt (fun s => deltaX4 x1 x2 x3 (f4 s) (f5 s) (f6 s))
      (-2 * x1 * f4' + (x1 + x2 - f6 t) * f5' + (x1 + x3 - f5 t) * f6') t := by
  have h : (fun s => deltaX4 x1 x2 x3 (f4 s) (f5 s) (f6 s)) =
      fun s => (-x2 * x3 + x1 * (-x1 + x2 + x3)) + ((-2 * x1) * f4 s +
        ((x1 + x2) * f5 s + ((x1 + x3) * f6 s - f5 s * f6 s))) := by
    funext s; unfold deltaX4; ring
  rw [h]
  exact ((hasDerivAt_const t _).add ((hf4.const_mul (-2 * x1)).add
    ((hf5.const_mul (x1 + x2)).add ((hf6.const_mul (x1 + x3)).sub (hf5.mul hf6))))).congr_deriv (by
      ring)

private theorem hasDerivAt_deltaX_456 {x1 x2 x3 t f4' f5' f6' : ℝ} {f4 f5 f6 : ℝ → ℝ}
    (hf4 : HasDerivAt f4 f4' t) (hf5 : HasDerivAt f5 f5' t) (hf6 : HasDerivAt f6 f6' t) :
    HasDerivAt (fun s => deltaX x1 x2 x3 (f4 s) (f5 s) (f6 s))
      (f4' * deltaX4 x1 x2 x3 (f4 t) (f5 t) (f6 t) +
       f5' * deltaX4 x2 x3 x1 (f5 t) (f6 t) (f4 t) +
       f6' * deltaX4 x3 x1 x2 (f6 t) (f4 t) (f5 t)) t := by
  have h : (fun s => deltaX x1 x2 x3 (f4 s) (f5 s) (f6 s)) =
      fun s => (x1 * f4 s) * ((-x1 + x2 + x3) - f4 s + f5 s + f6 s) +
        ((x2 * f5 s) * ((x1 - x2 + x3) + f4 s - f5 s + f6 s) +
        ((x3 * f6 s) * ((x1 + x2 - x3) + f4 s + f5 s - f6 s) -
        ((x2 * x3) * f4 s + ((x1 * x3) * f5 s + ((x1 * x2) * f6 s + f4 s * f5 s * f6 s))))) := by
    funext s; unfold deltaX; ring
  rw [h]
  have hc := fun v : ℝ => hasDerivAt_const t v
  have h1 := (hf4.const_mul x1).mul (((((hc (-x1 + x2 + x3)).sub hf4).add hf5).add hf6))
  have h2 := (hf5.const_mul x2).mul (((((hc (x1 - x2 + x3)).add hf4).sub hf5).add hf6))
  have h3 := (hf6.const_mul x3).mul (((((hc (x1 + x2 - x3)).add hf4).add hf5).sub hf6))
  have h4 := (hf4.const_mul (x2 * x3)).add ((hf5.const_mul (x1 * x3)).add ((hf6.const_mul (x1 *
    x2)).add ((hf4.mul hf5).mul hf6)))
  exact (h1.add (h2.add (h3.sub h4))).congr_deriv (by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    unfold deltaX4
    ring)

private theorem hasDerivAt_dihY_chain {a b c t f4' f5' f6' : ℝ} {f4 f5 f6 : ℝ → ℝ}
    (ha : 0 < a) (hDa : 0 < deltaY a b c (f4 t) (f5 t) (f6 t))
    (_huab : 0 < upsX (a * a) (b * b) (f6 t * f6 t))
    (_huac : 0 < upsX (a * a) (c * c) (f5 t * f5 t))
    (hf4 : HasDerivAt (fun s => f4 s * f4 s) f4' t)
    (hf5 : HasDerivAt (fun s => f5 s * f5 s) f5' t)
    (hf6 : HasDerivAt (fun s => f6 s * f6 s) f6' t) :
    let x1 := a * a; let x2 := b * b; let x3 := c * c
    let x4 := f4 t * f4 t; let x5 := f5 t * f5 t; let x6 := f6 t * f6 t
    let D := deltaY a b c (f4 t) (f5 t) (f6 t)
    let d4 := deltaX4 x1 x2 x3 x4 x5 x6
    let d42 := deltaX4 x2 x3 x1 x5 x6 x4
    let d43 := deltaX4 x3 x1 x2 x6 x4 x5
    HasDerivAt (fun s => dihY a b c (f4 s) (f5 s) (f6 s))
      (a * (2 * D * (2 * x1 * f4' - (x1 + x2 - x6) * f5' - (x1 + x3 - x5) * f6') +
            d4 * (f4' * d4 + f5' * d42 + f6' * d43)) /
        (upsX x1 x2 x6 * upsX x1 x3 x5 * Real.sqrt D)) t := by
  intro x1 x2 x3 x4 x5 x6 D d4 d42 d43
  have hDa_d : HasDerivAt (fun s => deltaY a b c (f4 s) (f5 s) (f6 s))
      (f4' * d4 + f5' * d42 + f6' * d43) t :=
    hasDerivAt_deltaX_456 hf4 hf5 hf6
  have hD_ev : ∀ᶠ s in 𝓝 t, 0 < deltaY a b c (f4 s) (f5 s) (f6 s) :=
    hDa_d.continuousAt.eventually (Ioi_mem_nhds hDa)
  have hev : (fun s => dihY a b c (f4 s) (f5 s) (f6 s)) =ᶠ[𝓝 t]
      (fun s => Real.pi / 2 + Real.arctan (-deltaX4 x1 x2 x3 (f4 s * f4 s) (f5 s * f5 s) (f6 s * f6
        s) *
        (2 * a * Real.sqrt (deltaY a b c (f4 s) (f5 s) (f6 s)))⁻¹)) := by
    filter_upwards [hD_ev] with s hs
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn ha hs]
    congr 2; congr 1; congr 1
    unfold deltaY
    rw [show 4 * (a * a) * deltaX (a * a) (b * b) (c * c) (f4 s * f4 s) (f5 s * f5 s) (f6 s * f6 s)
      =
        (2 * a) ^ 2 * deltaX (a * a) (b * b) (c * c) (f4 s * f4 s) (f5 s * f5 s) (f6 s * f6 s) by
          ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hd4_d : HasDerivAt (fun s => -deltaX4 x1 x2 x3 (f4 s * f4 s) (f5 s * f5 s) (f6 s * f6 s))
      (2 * x1 * f4' - (x1 + x2 - x6) * f5' - (x1 + x3 - x5) * f6') t :=
    (hasDerivAt_deltaX4_456 hf4 hf5 hf6).neg.congr_deriv (by ring)
  have hsq_d : HasDerivAt (fun s => 2 * a * Real.sqrt (deltaY a b c (f4 s) (f5 s) (f6 s)))
      (2 * a * ((f4' * d4 + f5' * d42 + f6' * d43) / (2 * Real.sqrt D))) t :=
    (hDa_d.sqrt (ne_of_gt hDa)).const_mul (2 * a)
  have hsd_ne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDa)
  have hden_ne : 2 * a * Real.sqrt D ≠ 0 := by positivity
  have hq_d := (hd4_d.mul (hsq_d.inv hden_ne)).arctan.const_add (Real.pi / 2)
  refine (hq_d.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsd_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hDa)
  have hid_u : 4 * x1 * D + d4 ^ 2 = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    unfold D d4 deltaY deltaX deltaX4 upsX x1 x2 x3 x4 x5 x6; ring
  have h1 : 1 + (-d4 * (2 * a * Real.sqrt D)⁻¹) ^ 2 = (upsX x1 x2 x6 * upsX x1 x3 x5) / (4 * x1 * D)
    := by
    have hsq1 : (-d4 * (2 * a * Real.sqrt D)⁻¹) ^ 2 = d4 ^ 2 / (4 * x1 * D) := by
      rw [mul_pow, inv_pow, mul_pow, mul_pow, hsd_sq, div_eq_mul_inv]; unfold x1; ring
    have hx1 : x1 ≠ 0 := by unfold x1; positivity
    have hD_ne : D ≠ 0 := ne_of_gt hDa
    rw [hsq1, ← hid_u]
    field_simp [hx1, hD_ne]
  simp only [Pi.mul_apply, Pi.inv_apply]
  change 1 / (1 + (-d4 * (2 * a * Real.sqrt D)⁻¹) ^ 2) *
      ((2 * x1 * f4' - (x1 + x2 - x6) * f5' - (x1 + x3 - x5) * f6') * (2 * a * Real.sqrt D)⁻¹ +
        -d4 * (-(2 * a * ((f4' * d4 + f5' * d42 + f6' * d43) / (2 * Real.sqrt D))) /
          (2 * a * Real.sqrt D) ^ 2)) = _
  rw [h1]
  field_simp [ne_of_gt ha, hsd_ne, ne_of_gt _huab, ne_of_gt _huac, ne_of_gt hDa]
  rw [hsd_sq]
  unfold x1; ring

private theorem partial_x4_taum_eq_mPolyCore {r1 r2 r3 y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    let D := deltaY y1 y2 y3 y4 y5 y6
    let d41 := deltaX4 x1 x2 x3 x4 x5 x6
    let d42 := deltaX4 x2 x3 x1 x5 x6 x4
    let d43 := deltaX4 x3 x1 x2 x6 x4 x5
    r1 * (y1 * (2 * D * (2 * x1) + d41 * d41) / (upsX x1 x2 x6 * upsX x1 x3 x5 * Real.sqrt D)) +
    r2 * (y2 * (2 * D * (-(x2 + x1 - x6)) + d42 * d41) / (upsX x2 x3 x4 * upsX x1 x2 x6 * Real.sqrt
      D)) +
    r3 * (y3 * (2 * D * (-(x3 + x1 - x5)) + d43 * d41) / (upsX x1 x3 x5 * upsX x2 x3 x4 * Real.sqrt
      D)) =
    mPolyCore r1 r2 r3 y1 y2 y3 y4 y5 y6 / (2 * y2 * y3 * upsX x2 x3 x4 * Real.sqrt D) := by
  intro x1 x2 x3 x4 x5 x6 D d41 d42 d43
  have hsd_ne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hu4_ne : upsX x2 x3 x4 ≠ 0 := ne_of_gt hu4
  have hu5_ne : upsX x1 x3 x5 ≠ 0 := ne_of_gt hu5
  have hu6_ne : upsX x1 x2 x6 ≠ 0 := ne_of_gt hu6
  have hid1 : 2 * D * (2 * x1) + d41 * d41 = upsX x1 x2 x6 * upsX x1 x3 x5 := by
    unfold D d41 deltaY deltaX deltaX4 upsX; ring
  have hid2 : 2 * x2 * (2 * D * (-(x2 + x1 - x6)) + d42 * d41) =
      upsX x1 x2 x6 * (d42 * (x2 + x3 - x4) - (x1 + x2 - x6) * upsX x2 x3 x4) := by
    unfold D d41 d42 deltaY deltaX deltaX4 upsX; ring
  have hid3 : 2 * x3 * (2 * D * (-(x3 + x1 - x5)) + d43 * d41) =
      upsX x1 x3 x5 * (d43 * (x2 + x3 - x4) - (x1 + x3 - x5) * upsX x2 x3 x4) := by
    unfold D d41 d43 deltaY deltaX deltaX4 upsX; ring
  have ht1 : y1 * (2 * D * (2 * x1) + d41 * d41) / (upsX x1 x2 x6 * upsX x1 x3 x5 * Real.sqrt D) =
      (2 * y1 * y2 * y3 * upsX x2 x3 x4) / (2 * y2 * y3 * upsX x2 x3 x4 * Real.sqrt D) := by
    rw [hid1]; field_simp [ne_of_gt hy2, ne_of_gt hy3, hu4_ne, hu5_ne, hu6_ne, hsd_ne]
  have ht2 : y2 * (2 * D * (-(x2 + x1 - x6)) + d42 * d41) / (upsX x2 x3 x4 * upsX x1 x2 x6 *
    Real.sqrt D) =
      (y3 * (d42 * (x2 + x3 - x4) - (x1 + x2 - x6) * upsX x2 x3 x4)) / (2 * y2 * y3 * upsX x2 x3 x4
        * Real.sqrt D) := by
    field_simp [ne_of_gt hy2, ne_of_gt hy3, hu4_ne, hu6_ne, hsd_ne]
    linear_combination hid2
  have ht3 : y3 * (2 * D * (-(x3 + x1 - x5)) + d43 * d41) / (upsX x1 x3 x5 * upsX x2 x3 x4 *
    Real.sqrt D) =
      (y2 * (d43 * (x2 + x3 - x4) - (x1 + x3 - x5) * upsX x2 x3 x4)) / (2 * y2 * y3 * upsX x2 x3 x4
        * Real.sqrt D) := by
    field_simp [ne_of_gt hy2, ne_of_gt hy3, hu4_ne, hu5_ne, hsd_ne]
    linear_combination hid3
  rw [ht1, ht2, ht3]
  have hu4_alt : 4 * (x2 * x3) - (x2 + x3 - x4) * (x2 + x3 - x4) = upsX x2 x3 x4 := by
    unfold upsX
    ring
  unfold mPolyCore
  dsimp only [x1, x2, x3, x4, x5, x6, d42, d43] at *
  rw [hu4_alt]
  ring

private theorem taum_simplex_deriv_combine
    (y1 y2 y3 y4 t y6 r1 r2 r3 D d41 d42 d43 U4 U5 U6 M4 M5 : ℝ)
    (hp4 : r1 * (y1 * (2 * D * (2 * (y1 * y1)) + d41 * d41) / (U6 * U5 * Real.sqrt D)) +
           r2 * (y2 * (2 * D * -(y2 * y2 + y1 * y1 - y6 * y6) + d42 * d41) / (U4 * U6 * Real.sqrt
             D)) +
           r3 * (y3 * (2 * D * -(y3 * y3 + y1 * y1 - t * t) + d43 * d41) / (U5 * U4 * Real.sqrt D))
             =
           M4 / (2 * y2 * y3 * U4 * Real.sqrt D))
    (hp5 : r2 * (y2 * (2 * D * (2 * (y2 * y2)) + d42 * d42) / (U4 * U6 * Real.sqrt D)) +
           r3 * (y3 * (2 * D * -(y3 * y3 + y2 * y2 - y4 * y4) + d43 * d42) / (U5 * U4 * Real.sqrt
             D)) +
           r1 * (y1 * (2 * D * -(y1 * y1 + y2 * y2 - y6 * y6) + d41 * d42) / (U6 * U5 * Real.sqrt
             D)) =
           M5 / (2 * y3 * y1 * U5 * Real.sqrt D)) :
    r1 * (y1 * (2 * D * (2 * (y1 * y1) * (-2 * y4) - (y1 * y1 + y2 * y2 - y6 * y6) * (2 * t) - (y1 *
      y1 + y3 * y3 - t * t) * 0) +
          d41 * ((-2 * y4) * d41 + (2 * t) * d42 + 0 * d43)) / (U6 * U5 * Real.sqrt D)) +
    r2 * (y2 * (2 * D * (2 * (y2 * y2) * (2 * t) - (y2 * y2 + y3 * y3 - y4 * y4) * 0 - (y2 * y2 + y1
      * y1 - y6 * y6) * (-2 * y4)) +
          d42 * ((2 * t) * d42 + 0 * d43 + (-2 * y4) * d41)) / (U4 * U6 * Real.sqrt D)) +
    r3 * (y3 * (2 * D * (2 * (y3 * y3) * 0 - (y3 * y3 + y1 * y1 - t * t) * (-2 * y4) - (y3 * y3 + y2
      * y2 - y4 * y4) * (2 * t)) +
          d43 * (0 * d43 + (-2 * y4) * d41 + (2 * t) * d42)) / (U5 * U4 * Real.sqrt D)) =
    -(y4 * M4 / (y2 * y3 * U4 * Real.sqrt D)) + t * M5 / (y3 * y1 * U5 * Real.sqrt D) := by
  linear_combination (-2 * y4) * hp4 + (2 * t) * hp5

private theorem hasDerivAt_taum_simplex_seg {y1 y2 y3 y6 t : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 (25 / 4 - y6 - t) t y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - t) * (25 / 4 - y6 - t)))
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (t * t))
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    let y4 := 25 / 4 - y6 - t
    HasDerivAt (fun s => taum y1 y2 y3 (25 / 4 - y6 - s) s y6)
      (-(y4 * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 t y6))) +
        t * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 /
          (y3 * y1 * upsX (y3 * y3) (y1 * y1) (t * t) * Real.sqrt (deltaY y2 y3 y1 t y6 y4))) t :=
            by
  intro y4
  have h4_d : HasDerivAt (fun s => 25 / 4 - y6 - s) (-1) t :=
    ((hasDerivAt_const t (25 / 4 - y6)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hx4_d : HasDerivAt (fun s => (25 / 4 - y6 - s) * (25 / 4 - y6 - s)) (-2 * y4) t :=
    (h4_d.mul h4_d).congr_deriv (by dsimp only [y4]; ring)
  have hx5_d : HasDerivAt (fun s => s * s) (2 * t) t :=
    ((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_deriv (by dsimp only [id_eq]; ring)
  have hx6_d : HasDerivAt (fun _ : ℝ => y6 * y6) 0 t := hasDerivAt_const t _
  have hd2 : deltaY y2 y3 y1 t y6 y4 = deltaY y1 y2 y3 y4 t y6 := by unfold deltaY deltaX; ring
  have hd3 : deltaY y3 y1 y2 y6 y4 t = deltaY y1 y2 y3 y4 t y6 := by unfold deltaY deltaX; ring
  have hu216 : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    unfold upsX
    ring
  have hu315 : upsX (y3 * y3) (y1 * y1) (t * t) = upsX (y1 * y1) (y3 * y3) (t * t) := by
    unfold upsX
    ring
  have hu324 : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
    unfold upsX
    ring
  have h1 := (hasDerivAt_dihY_chain (f4 := fun s => 25 / 4 - y6 - s) (f5 := fun s => s) (f6 := fun _
    => y6)
    hy1 hd hu6 hu5 hx4_d hx5_d hx6_d).const_mul (rho y1)
  have h2 := (hasDerivAt_dihY_chain (f4 := fun s => s) (f5 := fun _ => y6) (f6 := fun s => 25 / 4 -
    y6 - s)
    hy2 (by rw [hd2]; exact hd) hu4 (by rw [hu216]; exact hu6) hx5_d hx6_d hx4_d).const_mul (rho y2)
  have h3 := (hasDerivAt_dihY_chain (f4 := fun _ => y6) (f5 := fun s => 25 / 4 - y6 - s) (f6 := fun
    s => s)
    hy3 (by rw [hd3]; exact hd) (by rw [hu315]; exact hu5) (by rw [hu324]; exact hu4) hx6_d hx4_d
      hx5_d).const_mul (rho y3)
  have htaum : (fun s => taum y1 y2 y3 (25 / 4 - y6 - s) s y6) =
      (fun s => rho y1 * dihY y1 y2 y3 (25 / 4 - y6 - s) s y6 +
                rho y2 * dihY y2 y3 y1 s y6 (25 / 4 - y6 - s) +
                rho y3 * dihY y3 y1 y2 y6 (25 / 4 - y6 - s) s - (Real.pi + sol0)) := by
    funext s; exact taum_eq_rhoDih y1 y2 y3 (25 / 4 - y6 - s) s y6
  rw [htaum]
  refine (((h1.add h2).add h3).sub_const (Real.pi + sol0)).congr_deriv ?_
  have hp4 := partial_x4_taum_eq_mPolyCore (r1 := rho y1) (r2 := rho y2) (r3 := rho y3) hy1 hy2 hy3
    hd hu4 hu5 hu6
  have hp5 := partial_x4_taum_eq_mPolyCore (r1 := rho y2) (r2 := rho y3) (r3 := rho y1) hy2 hy3 hy1
    (by rw [hd2]; exact hd) (by rw [hu315]; exact hu5) (by rw [hu216]; exact hu6) hu4
  dsimp only at hd2 hd3 hu324 hp4 hp5 ⊢
  rw [hd2, hu216, hu315] at hp5
  rw [hd2, hd3, hu216, hu315, hu324]
  exact taum_simplex_deriv_combine y1 y2 y3 (25 / 4 - y6 - t) t y6 (rho y1) (rho y2) (rho y3)
    (deltaY y1 y2 y3 (25 / 4 - y6 - t) t y6)
    (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((25 / 4 - y6 - t) * (25 / 4 - y6 - t)) (t * t) (y6 *
      y6))
    (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) ((25 / 4 - y6 - t) * (25 / 4 - y6 -
      t)))
    (deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) ((25 / 4 - y6 - t) * (25 / 4 - y6 - t)) (t *
      t))
    (upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - t) * (25 / 4 - y6 - t)))
    (upsX (y1 * y1) (y3 * y3) (t * t))
    (upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 (25 / 4 - y6 - t) t y6)
    (mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 (25 / 4 - y6 - t))
    hp4 hp5

private theorem hasDerivAt_mPolyCore_simplex_four {y1 y2 y3 y6 t : ℝ}
    (hx4_d : HasDerivAt (fun s => (25 / 4 - y6 - s) * (25 / 4 - y6 - s))
      (-2 * (25 / 4 - y6 - t)) t)
    (hx5_d : HasDerivAt (fun s => s * s) (2 * t) t)
    (hx6_d : HasDerivAt (fun _ : ℝ => y6 * y6) 0 t) :
    let y4 := 25 / 4 - y6 - t
    let dM4_dx5 := 2 * (y2 * y2 * y3) *
      (2 * (rho y3 * (y2 * y3)) - rho y2 * (y2 * y2 + y3 * y3 - y4 * y4))
    HasDerivAt (fun s => mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 (25 / 4 - y6 - s)
    s y6)
      ((-2 * y4) * mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 +
        (2 * t) * dM4_dx5) t := by
  intro y4 dM4_dx5
  have hc := fun v : ℝ => hasDerivAt_const t v
  have ha1 := (hc (y2 * y2 + y3 * y3)).sub hx4_d
  have ha2 := (hc (y1 * y1 + y3 * y3)).sub hx5_d
  have ha3 := hc (y1 * y1 + y2 * y2 - y6 * y6)
  have hu := (hc (4 * (y2 * y2 * (y3 * y3)))).sub (ha1.mul ha1)
  have hd42s := hasDerivAt_deltaX4_456 (x1 := y2 * y2) (x2 := y3 * y3) (x3 := y1 * y1) hx5_d hx6_d
    hx4_d
  have hd43s := hasDerivAt_deltaX4_456 (x1 := y3 * y3) (x2 := y1 * y1) (x3 := y2 * y2) hx6_d hx4_d
    hx5_d
  have hraw := ((hc (2 * (rho y1 * (y1 * (y2 * y3))))).mul hu).add
    (((hc (rho y2 * y3)).mul ((hd42s.mul ha1).sub (ha3.mul hu))).add
     ((hc (rho y3 * y2)).mul ((hd43s.mul ha1).sub (ha2.mul hu))))
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; unfold mPolyCore; ring
  · simp only [Pi.sub_apply, Pi.mul_apply]
    unfold mpPolyCore dM4_dx5 deltaX4; dsimp only [y4]; ring

private theorem hasDerivAt_taum_simplex_second_deriv {y1 y2 y3 y6 t : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 (25 / 4 - y6 - t) t y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - t) * (25 / 4 - y6 - t)))
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (t * t)) :
    let y4 := 25 / 4 - y6 - t
    HasDerivAt (fun s =>
        -(((25 / 4 - y6 - s) * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 (25 / 4 - y6 - s) s y6)
          /
            (y2 * y3 * upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - s) * (25 / 4 - y6 - s)) *
              Real.sqrt (deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6))) +
        (s * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 s y6 (25 / 4 - y6 - s)) /
            (y3 * y1 * upsX (y3 * y3) (y1 * y1) (s * s) *
              Real.sqrt (deltaY y2 y3 y1 s y6 (25 / 4 - y6 - s))))
      (-simplexConcTarget (vec6 y1 y2 y3 2 t y6) / (y3 * Real.sqrt (deltaY y1 y2 y3 y4 t y6))) t :=
        by
  intro y4
  have hc := fun v : ℝ => hasDerivAt_const t v
  have h4_d : HasDerivAt (fun s => 25 / 4 - y6 - s) (-1) t :=
    ((hc (25 / 4 - y6)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hx4_d : HasDerivAt (fun s => (25 / 4 - y6 - s) * (25 / 4 - y6 - s)) (-2 * y4) t :=
    (h4_d.mul h4_d).congr_deriv (by dsimp only [y4]; ring)
  have hx5_d : HasDerivAt (fun s => s * s) (2 * t) t :=
    ((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_deriv (by dsimp only [id_eq]; ring)
  have hx6_d : HasDerivAt (fun _ : ℝ => y6 * y6) 0 t := hc _
  set D := deltaY y1 y2 y3 y4 t y6
  set sD := Real.sqrt D
  set d41 := deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6)
  set d42 := deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4)
  set U4 := upsX (y2 * y2) (y3 * y3) (y4 * y4)
  set U5 := upsX (y3 * y3) (y1 * y1) (t * t)
  have hD_d : HasDerivAt (fun s => deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6)
      ((-2 * y4) * d41 + (2 * t) * d42) t :=
    (hasDerivAt_deltaX_456 hx4_d hx5_d hx6_d).congr_deriv (by dsimp only [d41, d42, y4]; ring)
  have hsD_d : HasDerivAt (fun s => Real.sqrt (deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6))
      (((-2 * y4) * d41 + (2 * t) * d42) / (2 * sD)) t := hD_d.sqrt (ne_of_gt hd)
  have hU4_d : HasDerivAt (fun s => upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - s) * (25 / 4 - y6 -
    s)))
      (2 * (y2 * y2 + y3 * y3 - y4 * y4) * (-2 * y4)) t := by
    have h : (fun s => upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - s) * (25 / 4 - y6 - s))) =
        fun s => 4 * (y2 * y2 * (y3 * y3)) -
          (y2 * y2 + y3 * y3 - (25 / 4 - y6 - s) * (25 / 4 - y6 - s)) *
          (y2 * y2 + y3 * y3 - (25 / 4 - y6 - s) * (25 / 4 - y6 - s)) := by
      funext s; unfold upsX; ring
    rw [h]
    have ha := (hc (y2 * y2 + y3 * y3)).sub hx4_d
    exact ((hc (4 * (y2 * y2 * (y3 * y3)))).sub (ha.mul ha)).congr_deriv
      (by simp only [Pi.sub_apply]; dsimp only [y4]; ring)
  have hU5_d : HasDerivAt (fun s => upsX (y3 * y3) (y1 * y1) (s * s))
      (2 * (y3 * y3 + y1 * y1 - t * t) * (2 * t)) t := by
    have h : (fun s => upsX (y3 * y3) (y1 * y1) (s * s)) =
        fun s => 4 * (y3 * y3 * (y1 * y1)) - (y3 * y3 + y1 * y1 - s * s) * (y3 * y3 + y1 * y1 - s *
          s) := by
      funext s; unfold upsX; ring
    rw [h]
    have ha := (hc (y3 * y3 + y1 * y1)).sub hx5_d
    exact ((hc (4 * (y3 * y3 * (y1 * y1)))).sub (ha.mul ha)).congr_deriv (by
      simp only [Pi.sub_apply]
      ring)
  set dM4_dx5 := 2 * (y2 * y2 * y3) * (2 * (rho y3 * (y2 * y3)) - rho y2 * (y2 * y2 + y3 * y3 - y4 *
    y4))
  have hM4_d := hasDerivAt_mPolyCore_simplex_four (y1 := y1) (y2 := y2) (y3 := y3)
    hx4_d hx5_d hx6_d
  set dM5_dx4 := 2 * (y1 * y1 * y3) * (2 * (rho y3 * (y1 * y3)) - rho y1 * (y3 * y3 + y1 * y1 - t *
    t))
  have hM5_d : HasDerivAt (fun s => mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 s y6 (25 / 4 - y6
    - s))
      ((2 * t) * mpPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 + (-2 * y4) * dM5_dx4) t :=
        by
    have ha1 := (hc (y3 * y3 + y1 * y1)).sub hx5_d
    have ha2 := hc (y2 * y2 + y1 * y1 - y6 * y6)
    have ha3 := (hc (y2 * y2 + y3 * y3)).sub hx4_d
    have hu := (hc (4 * (y3 * y3 * (y1 * y1)))).sub (ha1.mul ha1)
    have hd42s := hasDerivAt_deltaX4_456 (x1 := y3 * y3) (x2 := y1 * y1) (x3 := y2 * y2) hx6_d hx4_d
      hx5_d
    have hd43s := hasDerivAt_deltaX4_456 (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) hx4_d hx5_d
      hx6_d
    have hraw := ((hc (2 * (rho y2 * (y2 * (y3 * y1))))).mul hu).add
      (((hc (rho y3 * y1)).mul ((hd42s.mul ha1).sub (ha3.mul hu))).add
       ((hc (rho y1 * y3)).mul ((hd43s.mul ha1).sub (ha2.mul hu))))
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; unfold mPolyCore; ring
    · simp only [Pi.sub_apply, Pi.mul_apply]
      unfold mpPolyCore dM5_dx4 deltaX4; dsimp only [y4]; ring
  have hu5' : 0 < U5 := by
    have : U5 = upsX (y1 * y1) (y3 * y3) (t * t) := by unfold U5 upsX; ring
    rwa [this]
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hd
  have hden4_ne : y2 * y3 * U4 * sD ≠ 0 := by positivity
  have hden5_ne : y3 * y1 * U5 * sD ≠ 0 := by positivity
  have hterm4 := ((h4_d.mul hM4_d).div (((hU4_d.const_mul (y2 * y3)).mul hsD_d)) hden4_ne).neg
  have hterm5 := (((hasDerivAt_id t).mul hM5_d).div (((hU5_d.const_mul (y3 * y1)).mul hsD_d))
    hden5_ne)
  refine ((hterm4.add hterm5).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.div_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
    have hdeq : deltaY y2 y3 y1 s y6 (25 / 4 - y6 - s) = deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6 :=
      by
      unfold deltaY deltaX; ring
    rw [hdeq]
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt (le_of_lt hd)
  have hy4_alt : (25 / 4 : ℝ) - t - y6 = y4 := by dsimp only [y4]; ring
  have hU4_eq : 4 * (y2 * y2 * (y3 * y3)) - (y2 * y2 + y3 * y3 - y4 * y4) * (y2 * y2 + y3 * y3 - y4
    * y4) = U4 := by
    unfold U4 upsX; ring
  have hU5_eq : 4 * (y3 * y3 * (y1 * y1)) - (y1 * y1 + y3 * y3 - t * t) * (y1 * y1 + y3 * y3 - t *
    t) = U5 := by
    unfold U5 upsX; ring
  have hU5_eq2 : 4 * (y3 * y3 * (y1 * y1)) - (y3 * y3 + y1 * y1 - t * t) * (y3 * y3 + y1 * y1 - t *
    t) = U5 := by
    unfold U5 upsX; ring
  have hd_sym : deltaY y2 y3 y1 t y6 y4 = D := by unfold D deltaY deltaX; ring
  simp only [simplexConcTarget, pureConcCore, vec6, Pi.mul_apply, hy4_alt, hd_sym]
  rw [hU4_eq, hU5_eq, hU5_eq2]
  change -(((-1 * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 +
        y4 * (-2 * y4 * mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 + 2 * t * dM4_dx5)) *
      (y2 * y3 * U4 * sD) -
      (y4 * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6) *
        (y2 * y3 * (2 * (y2 * y2 + y3 * y3 - y4 * y4) * (-2 * y4)) * sD +
          y2 * y3 * U4 * ((-2 * y4 * d41 + 2 * t * d42) / (2 * sD)))) / (y2 * y3 * U4 * sD) ^ 2) +
    ((1 * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 +
        t * (2 * t * mpPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 + -2 * y4 * dM5_dx4)) *
      (y3 * y1 * U5 * sD) -
      (t * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4) *
        (y3 * y1 * (2 * (y3 * y3 + y1 * y1 - t * t) * (2 * t)) * sD +
          y3 * y1 * U5 * ((-2 * y4 * d41 + 2 * t * d42) / (2 * sD)))) / (y3 * y1 * U5 * sD) ^ 2 = _
  have hU4_ne : U4 ≠ 0 := ne_of_gt hu4
  have hU5_ne : U5 ≠ 0 := ne_of_gt hu5'
  have hD_ne : D ≠ 0 := ne_of_gt hd
  have hsD_ne : sD ≠ 0 := ne_of_gt hsD_pos
  -- Key symmetry: mixed partial `t45 = t54`, factored by `(rho y1, rho y2, rho y3)` in `x_i =
  -- y_i^2`!
  have hsym45 : (2 * y4 * t) * (dM4_dx5 - mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 *
    (d42 * D⁻¹) * (1 / 2)) / (y2 * U4) =
      (2 * y4 * t) * (dM5_dx4 - mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 * (d41 * D⁻¹)
        * (1 / 2)) / (y1 * U5) := by
    rw [mul_div_assoc, mul_div_assoc]
    congr 1
    field_simp [ne_of_gt hy1, ne_of_gt hy2, hU4_ne, hU5_ne, hD_ne]
    set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
    set x4 := y4 * y4; set x5 := t * t; set x6 := y6 * y6
    set d43 := deltaX4 x3 x1 x2 x6 x4 x5
    have hD_x : D = deltaX x1 x2 x3 x4 x5 x6 := rfl
    have hU4_x : U4 = upsX x2 x3 x4 := rfl
    have hU5_x : U5 = upsX x3 x1 x5 := rfl
    have hM4_x : mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 =
        2 * (rho y1 * (y1 * (y2 * y3))) * U4 +
        (rho y2 * y3) * (d42 * (x2 + x3 - x4) - (x1 + x2 - x6) * U4) +
        (rho y3 * y2) * (d43 * (x2 + x3 - x4) - (x1 + x3 - x5) * U4) := by
      unfold mPolyCore; dsimp only; rw [hU4_eq]; ring
    have hM5_x : mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 =
        2 * (rho y2 * (y2 * (y3 * y1))) * U5 +
        (rho y3 * y1) * (d43 * (x3 + x1 - x5) - (x2 + x3 - x4) * U5) +
        (rho y1 * y3) * (d41 * (x3 + x1 - x5) - (x2 + x1 - x6) * U5) := by
      unfold mPolyCore; dsimp only; rw [hU5_eq2]; ring
    have hdM4_x : dM4_dx5 = 2 * (x2 * y3) * (2 * (rho y3 * (y2 * y3)) - rho y2 * (x2 + x3 - x4)) :=
      rfl
    have hdM5_x : dM5_dx4 = 2 * (x1 * y3) * (2 * (rho y3 * (y1 * y3)) - rho y1 * (x3 + x1 - x5)) :=
      rfl
    have hr1 : -2 * x1 * U5 * d42 =
        -4 * x1 * D * (x3 + x1 - x5) - d41 * (d41 * (x3 + x1 - x5) - (x2 + x1 - x6) * U5) := by
      rw [hD_x, hU5_x]; unfold d41 d42 deltaX deltaX4 upsX; ring
    have hr2 : -4 * x2 * D * (x2 + x3 - x4) - d42 * (d42 * (x2 + x3 - x4) - (x1 + x2 - x6) * U4) =
        -2 * x2 * U4 * d41 := by
      rw [hD_x, hU4_x]; unfold d41 d42 deltaX deltaX4 upsX; ring
    have hr3 : U5 * (8 * D * x2 * x3 - d42 * (d43 * (x2 + x3 - x4) - (x1 + x3 - x5) * U4)) =
        U4 * (8 * D * x1 * x3 - d41 * (d43 * (x3 + x1 - x5) - (x2 + x3 - x4) * U5)) := by
      rw [hD_x, hU4_x, hU5_x]; unfold d41 d42 d43 deltaX deltaX4 upsX; ring
    have hx1 : y1 * y1 = x1 := rfl
    have hx2 : y2 * y2 = x2 := rfl
    have hx3 : y3 * y3 = x3 := rfl
    rw [hM4_x, hM5_x, hdM4_x, hdM5_x]
    linear_combination (rho y1 * y2 * y3 * U4) * hr1 + (rho y2 * y1 * y3 * U5) * hr2 +
      (rho y3 * y1 * y2) * hr3 +
      (rho y1 * y2 * y3 * U4 * (-2 * U5 * d42)) * hx1 +
      (rho y2 * y1 * y3 * U5 * (2 * U4 * d41)) * hx2 +
      (rho y3 * y1 * y2 * (8 * D * (U5 * x2 - U4 * x1))) * hx3
  have hpart4 : -(((-1 * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 +
        y4 * (-2 * y4 * mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 + 2 * t * dM4_dx5)) *
      (y2 * y3 * U4 * sD) -
      (y4 * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6) *
        (y2 * y3 * (2 * (y2 * y2 + y3 * y3 - y4 * y4) * (-2 * y4)) * sD +
          y2 * y3 * U4 * ((-2 * y4 * d41 + 2 * t * d42) / (2 * sD)))) / (y2 * y3 * U4 * sD) ^ 2) =
      -((mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 *
          (y4 * y4 * (2 * (2 * (y2 * y2 + y3 * y3 - y4 * y4)) * U4⁻¹ + d41 * D⁻¹) - 1) -
          2 * (y4 * y4) * mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6) / (y2 * U4) +
        (2 * y4 * t) * (dM4_dx5 - mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 t y6 * (d42 *
          D⁻¹) * (1 / 2)) / (y2 * U4)) /
        (y3 * sD) := by
    field_simp [ne_of_gt hy2, ne_of_gt hy3, hU4_ne, hD_ne, hsD_ne]
    rw [hsD_sq]; ring
  have hpart5 : ((1 * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 +
        t * (2 * t * mpPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 + -2 * y4 * dM5_dx4)) *
      (y3 * y1 * U5 * sD) -
      (t * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4) *
        (y3 * y1 * (2 * (y3 * y3 + y1 * y1 - t * t) * (2 * t)) * sD +
          y3 * y1 * U5 * ((-2 * y4 * d41 + 2 * t * d42) / (2 * sD)))) / (y3 * y1 * U5 * sD) ^ 2 =
      -((mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 *
          (t * t * (2 * (2 * (y3 * y3 + y1 * y1 - t * t)) * U5⁻¹ + d42 * D⁻¹) - 1) -
          2 * (t * t) * mpPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4) / (y1 * U5) +
        (2 * y4 * t) * (dM5_dx4 - mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 t y6 y4 * (d41 *
          D⁻¹) * (1 / 2)) / (y1 * U5)) /
        (y3 * sD) := by
    field_simp [ne_of_gt hy1, ne_of_gt hy3, hU5_ne, hD_ne, hsD_ne]
    rw [hsD_sq]; ring
  rw [hpart4, hpart5, ← hsym45]
  dsimp only [D, d41, d42, dM4_dx5]
  ring

/-- **1D Simplex Segment Endpoint Minimum** (`nliLp_7761782916`):
if `0 < simplexConcTarget (vec6 y1 y2 y3 2 t y6)` on `(a, b)`, then `t ↦ taum y1 y2 y3 (25/4 - y6 -
t) t y6`
attains its minimum on `[a, b]` at `{a, b}`! -/
theorem taum_simplex_min_at_endpoints {y1 y2 y3 y6 a b t : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : ∀ s ∈ Set.Icc a b, 0 < deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6)
    (hu4 : ∀ s ∈ Set.Icc a b, 0 < upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - s) * (25 / 4 - y6 - s)))
    (hu5 : ∀ s ∈ Set.Icc a b, 0 < upsX (y1 * y1) (y3 * y3) (s * s))
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hsc : ∀ s ∈ Set.Ioo a b, 0 < simplexConcTarget (vec6 y1 y2 y3 2 s y6))
    (ht : t ∈ Set.Icc a b) :
    min (taum y1 y2 y3 (25 / 4 - y6 - a) a y6) (taum y1 y2 y3 (25 / 4 - y6 - b) b y6) ≤
      taum y1 y2 y3 (25 / 4 - y6 - t) t y6 := by
  refine min_at_endpoints_of_weighted_deriv_neg
    (g := fun s => taum y1 y2 y3 (25 / 4 - y6 - s) s y6)
    (g' := fun s =>
      -(((25 / 4 - y6 - s) * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 (25 / 4 - y6 - s) s y6) /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) ((25 / 4 - y6 - s) * (25 / 4 - y6 - s)) *
            Real.sqrt (deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6))) +
      (s * mPolyCore (rho y2) (rho y3) (rho y1) y2 y3 y1 s y6 (25 / 4 - y6 - s)) /
          (y3 * y1 * upsX (y3 * y3) (y1 * y1) (s * s) *
            Real.sqrt (deltaY y2 y3 y1 s y6 (25 / 4 - y6 - s))))
    (W := fun _ => 1)
    (h' := fun s => -simplexConcTarget (vec6 y1 y2 y3 2 s y6) /
      (y3 * Real.sqrt (deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6))) ?_ ?_ ?_ ?_ ht
  · intro s hs; exact hasDerivAt_taum_simplex_seg hy1 hy2 hy3 (hd s hs) (hu4 s hs) (hu5 s hs) hu6
  · intro _ _; norm_num
  · intro s hs
    simpa [one_mul] using
      hasDerivAt_taum_simplex_second_deriv hy1 hy2 hy3 (hd s hs) (hu4 s hs) (hu5 s hs)
  · intro s hs
    have hpos_sc := hsc s hs
    have hden : 0 < y3 * Real.sqrt (deltaY y1 y2 y3 (25 / 4 - y6 - s) s y6) := by
      have := Real.sqrt_pos.mpr (hd s (Set.Ioo_subset_Icc_self hs)); positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)

end Kepler.Nli.LpCompact.CloseW1
