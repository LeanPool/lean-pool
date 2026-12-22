/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound

/-!
# Lp829Spherical

Kepler.Nli.Tier1Diet.W64b5b.Lp829Spherical — 0-Leaf Analytic Spherical-Triangle Monotonicity
for the 5-Sibling `LP829` Family (`8293089898`, `6404645741`, `1968758929`, `6723997360`,
`2513405547`).

Key results (all pure analytic, zero leaves, True Standard Three):
1. `x4StarGtVal_mono_cTan`: `x4StarGtVal (1 / (1 + cTan)) lb` is increasing in `cTan`, so the
   single shared 5D certificate `W5b_8293089898_x4StarLb` (`cTan = 833/1000`, `lb = 5041/2500`)
   implies `5041/2500 < x4*` across all 5 siblings.
2. `scoutTaumVal_hasDerivAt_y5` & `scoutTaumVal_monoOn_y5` / `scoutTaumVal_monoOn_y6`:
   exact closed-form derivatives of `scoutTaumVal` w.r.t. `y5` and `y6` show strict positivity
   whenever `y1, y2, y3 ∈ [2, 63/25]` and `x4* > 5041/2500`, collapsing the 5D hypersurface
   problem to the 3D slice `y5 = 301/100, y6 = 2` (`scoutTaumVal_ge_3d`).
3. `lp6404_ivt_disj`: IVT bridge collapsing `#17 6404645741` to 3D `scout3d` + 4D `y42_4d` +
`d6y42`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact


/-! ## 1. Basic Box & `rho` / `upsX` / `deltaX` Helpers -/

theorem upsX_heron_sph (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  unfold upsX; ring

theorem upsX_pos_tri_sph {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 71 / 50 ≤ c ∧ c ≤ 39 / 10) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_heron_sph]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < -a + b + c := by linarith
  positivity

theorem sq_mem_252_sph {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 :=
  ⟨by have := mul_le_mul h.1 h.1 (by norm_num) (by linarith); linarith,
   by have := mul_le_mul h.2 h.2 (by linarith) (by norm_num); linarith⟩

theorem sq_mem_39_sph {z : ℝ} (h : 301 / 100 ≤ z ∧ z ≤ 39 / 10) :
    90601 / 10000 ≤ z * z ∧ z * z ≤ 1521 / 100 :=
  ⟨by have := mul_le_mul h.1 h.1 (by norm_num) (by linarith); linarith,
   by have := mul_le_mul h.2 h.2 (by linarith) (by norm_num); linarith⟩

theorem deltaX4_pos_829_sph {x1 x2 x3 t x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625) (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625) (ht : 2 ≤ t ∧ t ≤ 3969 / 625)
    (h5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 1521 / 100) (h6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    0 < deltaX4 x1 x2 x3 t x5 x6 := by
  have hdecomp : deltaX4 x1 x2 x3 t x5 x6 =
      deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6
      + (x1 + x5 - x3) * (x2 - 4)
      + (x1 + x6 - 4) * (x3 - 4)
      + (x1 + 4 - x6) * (x5 - 90601 / 10000)
      + 2 * x1 * (3969 / 625 - t) := by
    unfold deltaX4; ring
  have hbase : 0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6 := by
    have hcx : ∀ z : ℝ, 4 ≤ z ∧ z ≤ 3969 / 625 →
        0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) 4 →
        0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) (3969 / 625) →
        0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) z := fun z hz hlo hhi => by
      have hid : (3969 / 625 - 4 : ℝ) * deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) z =
          (3969 / 625 - z) * deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) 4 +
          (z - 4) * deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) (3969 / 625) := by
        unfold deltaX4; ring
      have hsum : 0 < (3969 / 625 - z) * deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) 4 +
          (z - 4) * deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) (3969 / 625) := by
        rcases eq_or_lt_of_le hz.1 with rfl | hgt
        · linarith
        · have := mul_nonneg (sub_nonneg.mpr hz.2) hlo.le
          have := mul_pos (sub_pos.mpr hgt) hhi
          linarith
      exact pos_of_mul_pos_right (show 0 < (3969 / 625 - 4 : ℝ) * deltaX4 x1 4 4 (3969 / 625) (90601
        / 10000) z by rw [hid]; exact hsum) (by norm_num)
    have hconc : ∀ z : ℝ,
        0 < deltaX4 4 4 4 (3969 / 625) (90601 / 10000) z →
        0 < deltaX4 (3969 / 625) 4 4 (3969 / 625) (90601 / 10000) z →
        0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) z := fun z hlo hhi => by
      have hid : (3969 / 625 - 4 : ℝ) * deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) z =
          (3969 / 625 - x1) * deltaX4 4 4 4 (3969 / 625) (90601 / 10000) z +
          (x1 - 4) * deltaX4 (3969 / 625) 4 4 (3969 / 625) (90601 / 10000) z +
          (3969 / 625 - 4) * ((3969 / 625 - x1) * (x1 - 4)) := by
        unfold deltaX4; ring
      have hq : 0 ≤ (3969 / 625 - 4 : ℝ) * ((3969 / 625 - x1) * (x1 - 4)) :=
        mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
      have hsum : 0 < (3969 / 625 - x1) * deltaX4 4 4 4 (3969 / 625) (90601 / 10000) z +
          (x1 - 4) * deltaX4 (3969 / 625) 4 4 (3969 / 625) (90601 / 10000) z := by
        rcases eq_or_lt_of_le h1.1 with rfl | hgt
        · linarith
        · have := mul_nonneg (sub_nonneg.mpr h1.2) hlo.le
          have := mul_pos (sub_pos.mpr hgt) hhi
          linarith
      exact pos_of_mul_pos_right (show 0 < (3969 / 625 - 4 : ℝ) * deltaX4 x1 4 4 (3969 / 625) (90601
        / 10000) z by rw [hid]; linarith) (by norm_num)
    exact hcx x6 h6
      (hconc 4 (by unfold deltaX4; norm_num) (by unfold deltaX4; norm_num))
      (hconc (3969 / 625) (by unfold deltaX4; norm_num) (by unfold deltaX4; norm_num))
  have ht1 : 0 ≤ (x1 + x5 - x3) * (x2 - 4) := mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ (x1 + x6 - 4) * (x3 - 4) := mul_nonneg (by linarith) (by linarith)
  have ht3 : 0 ≤ (x1 + 4 - x6) * (x5 - 90601 / 10000) := mul_nonneg (by linarith) (by linarith)
  have ht4 : 0 ≤ 2 * x1 * (3969 / 625 - t) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem deltaX_concave_seg_sph {x1 x2 x3 a b t x5 x6 : ℝ}
    (hx1 : 0 < x1) (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 < deltaX x1 x2 x3 a x5 x6) (hb : 0 < deltaX x1 x2 x3 b x5 x6) :
    0 < deltaX x1 x2 x3 t x5 x6 := by
  rcases eq_or_lt_of_le (le_trans hat htb) with rfl | hab
  · have : t = a := le_antisymm htb hat; rwa [this]
  · have hba : 0 < b - a := sub_pos.mpr hab
    have hid : (b - a) * deltaX x1 x2 x3 t x5 x6 =
        (b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6
        + (b - a) * x1 * ((t - a) * (b - t)) := by
      unfold deltaX; ring
    have h1 : 0 ≤ (b - a) * x1 * ((t - a) * (b - t)) :=
      mul_nonneg (mul_nonneg hba.le hx1.le) (mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb))
    have h2 : 0 < (b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6 := by
      rcases eq_or_lt_of_le hat with rfl | hgt
      · have := mul_pos hba ha; linarith
      · have := mul_nonneg (sub_nonneg.mpr htb) ha.le
        have := mul_pos (sub_pos.mpr hgt) hb
        linarith
    exact pos_of_mul_pos_right (by linarith) hba.le

private theorem rho_bounds_252 {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) :
    1 ≤ rho y ∧ rho y ≤ 118 / 100 := by
  rw [rho_eq]
  have hc_pos : 0 < const1 := const1_pos
  have hc_hi : const1 ≤ 18 / 100 := by
    have hmem : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
    push_cast at hmem; linarith
  constructor
  · have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 13) hc_pos.le) (by linarith [hy.1]
    : 0 ≤ y - 2)
    linarith
  · have := mul_le_mul (mul_le_mul_of_nonneg_left hc_hi (by norm_num : (0 : ℝ) ≤ 25 / 13))
      (by linarith [hy.2] : y - 2 ≤ 13 / 25) (by linarith [hy.1] : 0 ≤ y - 2) (by norm_num)
    linarith

/-! ## 2. Exact `cTan`-Monotonicity of `x4StarGtVal` & Wing Symmetry -/

theorem x4StarGtVal_mono_cTan {c1 c2 lb : ℝ} {x : Fin 6 → ℝ}
    (hc1 : 0 < c1) (hc12 : c1 ≤ c2)
    (h : 0 < x4StarGtVal (1 / (1 + c1)) lb x) :
    0 < x4StarGtVal (1 / (1 + c2)) lb x := by
  unfold x4StarGtVal at h ⊢
  have hle : 1 / (1 + c2) ≤ 1 / (1 + c1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hsq : Real.sqrt (1 / (1 + c2)) ≤ Real.sqrt (1 / (1 + c1)) := Real.sqrt_le_sqrt hle
  have hnn : 0 ≤ Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) -
      (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) *
      Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) -
      (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hsq hnn
  linarith

theorem x4StarGtVal_swap2356 (inv1p lb y1 y2 y3 y5 y6 : ℝ) :
    x4StarGtVal inv1p lb (vec6 y1 y3 y2 2 y6 y5) =
      x4StarGtVal inv1p lb (vec6 y1 y2 y3 2 y5 y6) := by
  unfold x4StarGtVal; dsimp only [vec6]; ring

theorem scoutTaumVal_swap2356 (cTan cTau y1 y2 y3 y5 y6 : ℝ) :
    scoutTaumVal cTan cTau (vec6 y1 y3 y2 2 y6 y5) =
      scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
  unfold scoutTaumVal; dsimp only [vec6]; ring

/-! ## 3. Exact 0-Leaf Spherical-Triangle Derivative of `scoutTaumVal` -/

private theorem scout_den_sq_eq (y1 y2 y3 y5 y6 sc scp1 s126 s135 : ℝ)
    (hs126 : s126 ^ 2 = 4 * (y1 * y1) * (y2 * y2) - (y1 * y1 + y2 * y2 - y6 * y6) ^ 2)
    (hs135 : s135 ^ 2 = 4 * (y1 * y1) * (y3 * y3) - (y1 * y1 + y3 * y3 - y5 * y5) ^ 2)
    (hscp1 : scp1 ^ 2 = 1 + sc ^ 2) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x5 := y5 * y5; let x6 := y6 * y6
    let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
    let num2 := scp1 * (p135 * s126) - p126 * s135
    let den2 := 2 * sc * (y1 * y2) * s135
    let num3 := scp1 * (p126 * s135) - p135 * s126
    let den3 := 2 * sc * (y1 * y3) * s126
    den2 ^ 2 + num2 ^ 2 = den3 ^ 2 + num3 ^ 2 := by
  dsimp only
  linear_combination
    (4 * (y1 * y1) * (y2 * y2) * sc ^ 2 + (y1 * y1 + y2 * y2 - y6 * y6) ^ 2 -
      (y1 * y1 + y2 * y2 - y6 * y6) ^ 2 * scp1 ^ 2) * hs135
    + (-4 * (y1 * y1) * (y3 * y3) * sc ^ 2 - (y1 * y1 + y3 * y3 - y5 * y5) ^ 2 +
      (y1 * y1 + y3 * y3 - y5 * y5) ^ 2 * scp1 ^ 2) * hs126
    + (4 * (y1 * y1) * (y2 * y2) * (y1 * y1 + y3 * y3 - y5 * y5) ^ 2 -
      4 * (y1 * y1) * (y3 * y3) * (y1 * y1 + y2 * y2 - y6 * y6) ^ 2) * hscp1

private theorem scoutTaumVal_hasDerivAt_y5
    {cTan cTau y1 y2 y3 y5 y6 : ℝ}
    (hc : 0 < cTan) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hu126 : 0 < 4 * (y1 * y1) * (y2 * y2) - (y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y2 * y2 - y6
      * y6))
    (hu135 : 0 < 4 * (y1 * y1) * (y3 * y3) - (y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y3 * y3 - y5
      * y5)) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x5 := y5 * y5; let x6 := y6 * y6
    let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
    let s126 := Real.sqrt (4 * x1 * x2 - p126 * p126)
    let s135 := Real.sqrt (4 * x1 * x3 - p135 * p135)
    let sc := Real.sqrt cTan; let scp1 := Real.sqrt (1 + cTan)
    let num2 := scp1 * (p135 * s126) - p126 * s135
    let den2 := 2 * sc * (y1 * y2) * s135
    HasDerivAt (fun t => scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 t y6))
      (4 * sc * y1 * y3 * y5 * s126 / (s135 * (den2 ^ 2 + num2 ^ 2)) *
        (rho y2 * (4 * x1 * y2 * y3 * scp1) - rho y3 * (scp1 * p126 * p135 + s126 * s135))) y5 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := y5 * y5; set x6 := y6 * y6
  set p135 := x1 + x3 - x5; set p126 := x1 + x2 - x6
  set s126 := Real.sqrt (4 * x1 * x2 - p126 * p126)
  set s135 := Real.sqrt (4 * x1 * x3 - p135 * p135)
  set sc := Real.sqrt cTan; set scp1 := Real.sqrt (1 + cTan)
  set num2 := scp1 * (p135 * s126) - p126 * s135
  set den2 := 2 * sc * (y1 * y2) * s135
  set num3 := scp1 * (p126 * s135) - p135 * s126
  set den3 := 2 * sc * (y1 * y3) * s126
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hscp1 : 0 < scp1 := Real.sqrt_pos.mpr (by linarith)
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hden2_pos : 0 < den2 := by positivity
  have hden3_pos : 0 < den3 := by positivity
  have hD_pos : 0 < den2 ^ 2 + num2 ^ 2 := by positivity
  have hD_eq : den2 ^ 2 + num2 ^ 2 = den3 ^ 2 + num3 ^ 2 := by
    apply scout_den_sq_eq y1 y2 y3 y5 y6 sc scp1 s126 s135
    · rw [Real.sq_sqrt (le_of_lt hu126)]; ring
    · rw [Real.sq_sqrt (le_of_lt hu135)]; ring
    · rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + cTan), Real.sq_sqrt (le_of_lt hc)]
  have hs135_sq : s135 ^ 2 = 4 * x1 * x3 - p135 * p135 := Real.sq_sqrt (le_of_lt hu135)
  -- Derivatives of p(t) = x1 + x3 - t*t and s(t) = sqrt(4*x1*x3 - p(t)*p(t))
  have hp : HasDerivAt (fun t : ℝ => x1 + x3 - t * t) (-2 * y5) y5 := by
    have hsq := (hasDerivAt_id y5).mul (hasDerivAt_id y5)
    exact ((hasDerivAt_const y5 (x1 + x3)).sub hsq).congr_deriv (by dsimp only [id_eq]; ring)
  have hu : HasDerivAt (fun t : ℝ => 4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t * t))
      (4 * y5 * p135) y5 := by
    exact ((hasDerivAt_const y5 (4 * x1 * x3)).sub (hp.mul hp)).congr_deriv (by ring)
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t *
    t)))
      (2 * y5 * p135 / s135) y5 := by
    exact (hu.sqrt (ne_of_gt hu135)).congr_deriv (by
      change 4 * y5 * p135 / (2 * s135) = 2 * y5 * p135 / s135
      field_simp [ne_of_gt hs135]; ring)
  -- Derivative of q2(t) = num2(t) / den2(t)
  have hnum2 : HasDerivAt (fun t : ℝ =>
      scp1 * ((x1 + x3 - t * t) * s126) - p126 * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 +
        x3 - t * t)))
      (scp1 * ((-2 * y5) * s126) - p126 * (2 * y5 * p135 / s135)) y5 := by
    exact ((hp.mul_const s126).const_mul scp1).sub (hs.const_mul p126)
  have hden2 : HasDerivAt (fun t : ℝ =>
      2 * sc * (y1 * y2) * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t * t)))
      (2 * sc * (y1 * y2) * (2 * y5 * p135 / s135)) y5 :=
    hs.const_mul (2 * sc * (y1 * y2))
  have hq2_val : ((scp1 * ((-2 * y5) * s126) - p126 * (2 * y5 * p135 / s135)) * den2 -
      num2 * (2 * sc * (y1 * y2) * (2 * y5 * p135 / s135))) / den2 ^ 2 =
      -(4 * sc * y1 * y3 * y5 * s126 * (4 * x1 * y2 * y3 * scp1) / (s135 * den2 ^ 2)) := by
    have hs135_ne : s135 ≠ 0 := ne_of_gt hs135
    have hden2_ne : den2 ≠ 0 := ne_of_gt hden2_pos
    field_simp [hs135_ne, hden2_ne]
    simp only [den2, num2]
    linear_combination (-4 * sc * y1 * y2 * scp1 * s126) * hs135_sq
  have hq2 := (hnum2.div hden2 (ne_of_gt hden2_pos)).congr_deriv hq2_val
  have hdih2_deriv : HasDerivAt (fun t : ℝ =>
      Real.pi / 2 - Real.arctan (
        (scp1 * ((x1 + x3 - t * t) * s126) - p126 * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1
          + x3 - t * t))) /
        (2 * sc * (y1 * y2) * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t * t)))))
      (4 * sc * y1 * y3 * y5 * s126 * (4 * x1 * y2 * y3 * scp1) / (s135 * (den2 ^ 2 + num2 ^ 2))) y5
        := by
    have h1 := (hasDerivAt_const y5 (Real.pi / 2)).sub (hq2.arctan)
    refine h1.congr_deriv ?_
    have h1q : 1 + (num2 / den2) ^ 2 = (den2 ^ 2 + num2 ^ 2) / den2 ^ 2 := by
      field_simp [ne_of_gt hden2_pos]
    dsimp only [Pi.div_apply]
    change 0 - 1 / (1 + (num2 / den2) ^ 2) *
        -(4 * sc * y1 * y3 * y5 * s126 * (4 * x1 * y2 * y3 * scp1) / (s135 * den2 ^ 2)) = _
    rw [h1q]
    field_simp [ne_of_gt hs135, ne_of_gt hden2_pos, ne_of_gt hD_pos]; ring
  -- Derivative of q3(t) = num3(t) / den3
  have hnum3 : HasDerivAt (fun t : ℝ =>
      scp1 * (p126 * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t * t))) -
        (x1 + x3 - t * t) * s126)
      (2 * y5 * (scp1 * p126 * p135 + s126 * s135) / s135) y5 := by
    refine (((hs.const_mul p126).const_mul scp1).sub (hp.mul_const s126)).congr_deriv ?_
    field_simp [ne_of_gt hs135]; ring
  have hq3 := hnum3.div_const den3
  have hdih3_deriv : HasDerivAt (fun t : ℝ =>
      Real.pi / 2 - Real.arctan (
        (scp1 * (p126 * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t * t))) -
          (x1 + x3 - t * t) * s126) / den3))
      (-(4 * sc * y1 * y3 * y5 * s126 * (scp1 * p126 * p135 + s126 * s135) /
        (s135 * (den2 ^ 2 + num2 ^ 2)))) y5 := by
    have h1 := (hasDerivAt_const y5 (Real.pi / 2)).sub (hq3.arctan)
    refine h1.congr_deriv ?_
    have h1q : 1 + (num3 / den3) ^ 2 = (den3 ^ 2 + num3 ^ 2) / den3 ^ 2 := by
      field_simp [ne_of_gt hden3_pos]
    change 0 - 1 / (1 + (num3 / den3) ^ 2) *
        (2 * y5 * (scp1 * p126 * p135 + s126 * s135) / s135 / den3) = _
    rw [h1q, ← hD_eq]
    field_simp [ne_of_gt hs135, ne_of_gt hden3_pos, ne_of_gt hD_pos]
    simp only [den3]; ring
  -- Assemble scoutTaumVal derivative
  have hfun : (fun t : ℝ => scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 t y6)) =
      (fun t => rho y1 * Real.arctan sc +
        rho y2 * (Real.pi / 2 - Real.arctan (
          (scp1 * ((x1 + x3 - t * t) * s126) - p126 * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) *
            (x1 + x3 - t * t))) /
          (2 * sc * (y1 * y2) * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t * t))))) +
        rho y3 * (Real.pi / 2 - Real.arctan (
          (scp1 * (p126 * Real.sqrt (4 * x1 * x3 - (x1 + x3 - t * t) * (x1 + x3 - t * t))) -
            (x1 + x3 - t * t) * s126) / den3)) -
        (Real.pi + sol0) - cTau) := by
    funext t; unfold scoutTaumVal; dsimp only [vec6, x1, x2, x3, x6, p126, s126, sc, scp1, den3]
  rw [hfun]
  have htot := (((hasDerivAt_const y5 (rho y1 * Real.arctan sc)).add
      (hdih2_deriv.const_mul (rho y2))).add
      (hdih3_deriv.const_mul (rho y3))).sub_const (Real.pi + sol0) |>.sub_const cTau
  refine htot.congr_deriv ?_
  ring

private theorem scoutTaumVal_deriv_y5_pos
    {cTan y1 y2 y3 y5 y6 : ℝ}
    (hc : 0 < cTan)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hy5 : 0 < y5)
    (hu126 : 0 < 4 * (y1 * y1) * (y2 * y2) - (y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y2 * y2 - y6
      * y6))
    (hu135 : 0 < 4 * (y1 * y1) * (y3 * y3) - (y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y3 * y3 - y5
      * y5))
    (hx4lb : 0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 y5 y6)) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x5 := y5 * y5; let x6 := y6 * y6
    let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
    let s126 := Real.sqrt (4 * x1 * x2 - p126 * p126)
    let s135 := Real.sqrt (4 * x1 * x3 - p135 * p135)
    let sc := Real.sqrt cTan; let scp1 := Real.sqrt (1 + cTan)
    let num2 := scp1 * (p135 * s126) - p126 * s135
    let den2 := 2 * sc * (y1 * y2) * s135
    0 < 4 * sc * y1 * y3 * y5 * s126 / (s135 * (den2 ^ 2 + num2 ^ 2)) *
        (rho y2 * (4 * x1 * y2 * y3 * scp1) - rho y3 * (scp1 * p126 * p135 + s126 * s135)) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := y5 * y5; set x6 := y6 * y6
  set p135 := x1 + x3 - x5; set p126 := x1 + x2 - x6
  set s126 := Real.sqrt (4 * x1 * x2 - p126 * p126)
  set s135 := Real.sqrt (4 * x1 * x3 - p135 * p135)
  set sc := Real.sqrt cTan; set scp1 := Real.sqrt (1 + cTan)
  set num2 := scp1 * (p135 * s126) - p126 * s135
  set den2 := 2 * sc * (y1 * y2) * s135
  have hy1 : 0 < y1 := by linarith [h1.1]
  have hy2 : 0 < y2 := by linarith [h2.1]
  have hy3 : 0 < y3 := by linarith [h3.1]
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hscp1 : 0 < scp1 := Real.sqrt_pos.mpr (by linarith)
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hden2 : 0 < den2 := by positivity
  have hpref : 0 < 4 * sc * y1 * y3 * y5 * s126 / (s135 * (den2 ^ 2 + num2 ^ 2)) := by positivity
  -- Extract `scp1 * p126 * p135 + s126 * s135 < 2 * x1 * scp1 * (x2 + x3 - 5041/2500)` from `hx4lb`
  have hinv_sqrt : Real.sqrt (1 / (1 + cTan)) = 1 / scp1 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hbound : scp1 * p126 * p135 + s126 * s135 < 2 * x1 * scp1 * (x2 + x3 - 5041 / 2500) := by
    unfold x4StarGtVal at hx4lb; dsimp only [vec6] at hx4lb
    have hlt : p126 * p135 + s126 * s135 * (1 / scp1) < 2 * x1 * (x2 + x3 - 5041 / 2500) := by
      rw [← hinv_sqrt]; linarith
    have hm := mul_lt_mul_of_pos_left hlt hscp1
    have hL : scp1 * (p126 * p135 + s126 * s135 * (1 / scp1)) = scp1 * p126 * p135 + s126 * s135 :=
      by
      field_simp [ne_of_gt hscp1]
    linarith
  -- Positivity of `rho y2 * (2 * y2 * y3) - rho y3 * (x2 + x3 - 5041/2500)` on `[2, 63/25]^2`
  have hr2 := rho_bounds_252 h2
  have hr3 := rho_bounds_252 h3
  have hquad_pos : 0 < 2 * y2 * y3 - (118 / 100 : ℝ) * (x2 + x3 - 5041 / 2500) := by
    have hid : 2 * y2 * y3 - (118 / 100 : ℝ) * (x2 + x3 - 5041 / 2500) =
        (118 / 100) * (y2 - 2) * (63 / 25 - y2) + (118 / 100) * (y3 - 2) * (63 / 25 - y3) +
        2 * (63 / 25 - y2) * (63 / 25 - y3) + (367 / 1250) * (63 / 25 - y2) +
        (367 / 1250) * (63 / 25 - y3) + 11651 / 125000 := by
      simp only [x2, x3]; ring
    rw [hid]
    have ht1 : 0 ≤ (118 / 100 : ℝ) * (y2 - 2) * (63 / 25 - y2) := by
      rw [mul_assoc]
      exact mul_nonneg (by norm_num) (mul_nonneg (by linarith [h2.1]) (by linarith [h2.2]))
    have ht2 : 0 ≤ (118 / 100 : ℝ) * (y3 - 2) * (63 / 25 - y3) := by
      rw [mul_assoc]
      exact mul_nonneg (by norm_num) (mul_nonneg (by linarith [h3.1]) (by linarith [h3.2]))
    have ht3 : 0 ≤ 2 * (63 / 25 - y2) * (63 / 25 - y3) := by
      rw [mul_assoc]
      exact mul_nonneg (by norm_num) (mul_nonneg (by linarith [h2.2]) (by linarith [h3.2]))
    linarith [h2.2, h3.2]
  have hx23_pos : 0 < x2 + x3 - 5041 / 2500 := by
    have := sq_mem_252_sph h2; have := sq_mem_252_sph h3; linarith
  have hrho_pos : 0 < rho y2 * (2 * y2 * y3) - rho y3 * (x2 + x3 - 5041 / 2500) := by
    have h1' : 2 * y2 * y3 ≤ rho y2 * (2 * y2 * y3) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hr2.1 (by positivity : 0 ≤ 2 * y2 * y3)
    have h2' : rho y3 * (x2 + x3 - 5041 / 2500) ≤ (118 / 100) * (x2 + x3 - 5041 / 2500) :=
      mul_le_mul_of_nonneg_right hr3.2 hx23_pos.le
    linarith
  have hbrack : 0 < rho y2 * (4 * x1 * y2 * y3 * scp1) - rho y3 * (scp1 * p126 * p135 + s126 * s135)
    := by
    have hr3_pos : 0 < rho y3 := by linarith [hr3.1]
    have hlt := mul_lt_mul_of_pos_left hbound hr3_pos
    have hscale : 0 < 2 * x1 * scp1 * (rho y2 * (2 * y2 * y3) - rho y3 * (x2 + x3 - 5041 / 2500)) :=
      mul_pos (by positivity) hrho_pos
    linarith
  exact mul_pos hpref hbrack

/-! ## 4. Monotonicity in `y5` and `y6`, and 5D → 3D Collapse -/

theorem scoutTaumVal_monoOn_y5
    {cTan cTau y1 y2 y3 a b y6 : ℝ}
    (hc : 0 < cTan)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (ha : 0 < a) (hab : a ≤ b)
    (hu126 : 0 < 4 * (y1 * y1) * (y2 * y2) - (y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y2 * y2 - y6
      * y6))
    (hdom : ∀ t ∈ Set.Icc a b,
      0 < 4 * (y1 * y1) * (y3 * y3) - (y1 * y1 + y3 * y3 - t * t) * (y1 * y1 + y3 * y3 - t * t) ∧
      0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 t y6)) :
    scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 a y6) ≤
      scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 b y6) := by
  let f : ℝ → ℝ := fun t => scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 t y6)
  have hhd : ∀ t ∈ Set.Icc a b, ∃ d, 0 < d ∧ HasDerivAt f d t := fun t ht => by
    obtain ⟨hu135, hx4lb⟩ := hdom t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    exact ⟨_, scoutTaumVal_deriv_y5_pos hc h1 h2 h3 ht_pos hu126 hu135 hx4lb,
      scoutTaumVal_hasDerivAt_y5 hc (by linarith [h1.1]) (by linarith [h2.1]) (by linarith [h3.1])
        ht_pos hu126 hu135⟩
  have hcont : ContinuousOn f (Set.Icc a b) := fun t ht => by
    obtain ⟨_, _, hd⟩ := hhd t ht; exact hd.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := fun t ht => by
    obtain ⟨_, _, hd⟩ := hhd t (interior_subset ht); exact
      hd.differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc a b), 0 ≤ deriv f t := fun t ht => by
    obtain ⟨d, hdpos, hd⟩ := hhd t (interior_subset ht); rw [hd.deriv]; exact le_of_lt hdpos
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnonneg
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem scoutTaumVal_monoOn_y6
    {cTan cTau y1 y2 y3 y5 a b : ℝ}
    (hc : 0 < cTan)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (ha : 0 < a) (hab : a ≤ b)
    (hu135 : 0 < 4 * (y1 * y1) * (y3 * y3) - (y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y3 * y3 - y5
      * y5))
    (hdom : ∀ t ∈ Set.Icc a b,
      0 < 4 * (y1 * y1) * (y2 * y2) - (y1 * y1 + y2 * y2 - t * t) * (y1 * y1 + y2 * y2 - t * t) ∧
      0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 y5 t)) :
    scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 a) ≤
      scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 b) := by
  rw [← scoutTaumVal_swap2356 cTan cTau y1 y2 y3 y5 a,
      ← scoutTaumVal_swap2356 cTan cTau y1 y2 y3 y5 b]
  exact scoutTaumVal_monoOn_y5 hc h1 h3 h2 ha hab hu135 fun t ht => by
    obtain ⟨hu, hx⟩ := hdom t ht
    exact ⟨hu, by rwa [x4StarGtVal_swap2356]⟩

theorem scoutTaumVal_ge_3d
    {cTan cTau y1 y2 y3 y5 y6 : ℝ}
    (hc : 0 < cTan)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hx4lb : ∀ t5 t6, (301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10) → (2 ≤ t6 ∧ t6 ≤ 63 / 25) →
      0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 t5 t6)) :
    scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 (301 / 100) 2) ≤
      scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
  have hu_eq : ∀ a b c : ℝ,
      4 * (a * a) * (b * b) - (a * a + b * b - c * c) * (a * a + b * b - c * c) =
        upsX (a * a) (b * b) (c * c) := fun a b c => by unfold upsX; ring
  have hstep5 : scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 (301 / 100) 2) ≤
      scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 2) := by
    refine scoutTaumVal_monoOn_y5 hc h1 h2 h3 (by norm_num) h5.1 ?_ fun t ht => ?_
    · rw [hu_eq]; exact upsX_pos_tri_sph h1 h2 ⟨by norm_num, by norm_num⟩
    · have ht5 : 301 / 100 ≤ t ∧ t ≤ 39 / 10 := ⟨ht.1, le_trans ht.2 h5.2⟩
      exact ⟨by rw [hu_eq]; exact upsX_pos_tri_sph h1 h3 ⟨by linarith [ht5.1], ht5.2⟩,
        hx4lb t 2 ht5 ⟨by norm_num, by norm_num⟩⟩
  have hstep6 : scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 2) ≤
      scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
    refine scoutTaumVal_monoOn_y6 hc h1 h2 h3 (by norm_num) h6.1 ?_ fun t ht => ?_
    · rw [hu_eq]; exact upsX_pos_tri_sph h1 h3 ⟨by linarith [h5.1], h5.2⟩
    · have ht6 : 2 ≤ t ∧ t ≤ 63 / 25 := ⟨ht.1, le_trans ht.2 h6.2⟩
      exact ⟨by rw [hu_eq]; exact upsX_pos_tri_sph h1 h2 ⟨by linarith [ht6.1], by linarith [ht6.2]⟩,
        hx4lb y5 t h5 ht6⟩
  exact le_trans hstep5 hstep6

/-! ## 5. Exact IVT Bridge for `#17 6404645741` -/

/-- If `x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 t5 t6) ≤ 0` on `b829_5d`, then
`deltaY y1 y2 y3 2 t5 t6 > 0` (since `0 < deltaX4(4) ≤ d4s < √U`). -/
theorem deltaY_y42_pos_of_x4StarGt_nonpos
    {cTan y1 y2 y3 t5 t6 : ℝ} (hc : 0 < cTan)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10)
    (h6 : 2 ≤ t6 ∧ t6 ≤ 63 / 25)
    (hle : x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 t5 t6) ≤ 0) :
    0 < deltaY y1 y2 y3 2 t5 t6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := t5 * t5; set x6 := t6 * t6
  have hx1b := sq_mem_252_sph h1; have hx2b := sq_mem_252_sph h2; have hx3b := sq_mem_252_sph h3
  have hx5b := sq_mem_39_sph h5; have hx6b := sq_mem_252_sph h6
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_tri_sph h1 h2 ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hu135 : 0 < upsX x1 x3 x5 := upsX_pos_tri_sph h1 h3 ⟨by linarith [h5.1], h5.2⟩
  set U := upsX x1 x2 x6 * upsX x1 x3 x5
  set d4s := Real.sqrt (U / (cTan + 1))
  have hU : 0 < U := mul_pos hu126 hu135
  have hd4s_sq : d4s ^ 2 = U / (cTan + 1) := Real.sq_sqrt (by positivity)
  have hd4_pos : 0 < deltaX4 x1 x2 x3 4 x5 x6 :=
    deltaX4_pos_829_sph hx1b hx2b hx3b (by norm_num) hx5b hx6b
  have hd4_le : deltaX4 x1 x2 x3 4 x5 x6 ≤ d4s := by
    unfold x4StarGtVal at hle; dsimp only [vec6] at hle
    have hu1 : 4 * x1 * x2 - (x1 + x2 - x6) * (x1 + x2 - x6) = upsX x1 x2 x6 := by unfold upsX; ring
    have hu2 : 4 * x1 * x3 - (x1 + x3 - x5) * (x1 + x3 - x5) = upsX x1 x3 x5 := by unfold upsX; ring
    have hlin : 2 * x1 * (x2 + x3 - 4) - (x1 + x2 - x6) * (x1 + x3 - x5) = deltaX4 x1 x2 x3 4 x5 x6
      := by
      unfold deltaX4; ring
    have hsq : Real.sqrt (upsX x1 x2 x6) * Real.sqrt (upsX x1 x3 x5) * Real.sqrt (1 / (1 + cTan)) =
      d4s := by
      rw [← Real.sqrt_mul (le_of_lt hu126), ← Real.sqrt_mul (mul_nonneg (le_of_lt hu126) (le_of_lt
        hu135))]
      change Real.sqrt (U * (1 / (1 + cTan))) = Real.sqrt (U / (cTan + 1))
      congr 1; ring
    change 2 * x1 * (x2 + x3 - 4) - (x1 + x2 - x6) * (x1 + x3 - x5) -
      Real.sqrt (4 * x1 * x2 - (x1 + x2 - x6) * (x1 + x2 - x6)) *
      Real.sqrt (4 * x1 * x3 - (x1 + x3 - x5) * (x1 + x3 - x5)) *
      Real.sqrt (1 / (1 + cTan)) ≤ 0 at hle
    rw [hu1, hu2, hlin, hsq] at hle; linarith
  have hdisc : 4 * x1 * deltaX x1 x2 x3 4 x5 x6 + deltaX4 x1 x2 x3 4 x5 x6 ^ 2 = U := by
    simp only [U, deltaX, deltaX4, upsX]; ring
  have hd4s_lt : d4s ^ 2 < U := by
    rw [hd4s_sq, div_lt_iff₀ (by linarith : (0 : ℝ) < cTan + 1)]
    have := mul_pos hU hc
    linarith
  have hd4_sq_le : deltaX4 x1 x2 x3 4 x5 x6 ^ 2 ≤ d4s ^ 2 := by
    have h := mul_le_mul hd4_le hd4_le hd4_pos.le (le_trans hd4_pos.le hd4_le)
    rw [← sq, ← sq] at h; exact h
  have h4x1D : 0 < 4 * x1 * deltaX x1 x2 x3 4 x5 x6 := by linarith
  unfold deltaY
  change 0 < deltaX x1 x2 x3 (2 * 2) x5 x6
  rw [show (2 : ℝ) * 2 = 4 by norm_num]
  exact pos_of_mul_pos_right h4x1D (by linarith [hx1b.1])

/-- At a root `x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 t5 t6) = 0`,
`2 * 2` equals the exact hypersurface value `x4*`. -/
theorem eq_x4s_of_x4StarGt_eq_zero
    {cTan y1 y2 y3 t5 t6 : ℝ} (_hc : 0 < cTan)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10)
    (h6 : 2 ≤ t6 ∧ t6 ≤ 63 / 25)
    (hzero : x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 t5 t6) = 0) :
    (2 : ℝ) * 2 =
      (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (t5 * t5) (t6 * t6) -
        Real.sqrt (upsX (y1 * y1) (y2 * y2) (t6 * t6) *
          upsX (y1 * y1) (y3 * y3) (t5 * t5) / (cTan + 1))) / (2 * (y1 * y1)) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := t5 * t5; set x6 := t6 * t6
  have hx1 : 0 < x1 := mul_pos (by linarith [h1.1]) (by linarith [h1.1])
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_tri_sph h1 h2 ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hu135 : 0 < upsX x1 x3 x5 := upsX_pos_tri_sph h1 h3 ⟨by linarith [h5.1], h5.2⟩
  unfold x4StarGtVal at hzero; dsimp only [vec6] at hzero
  have hu1 : 4 * x1 * x2 - (x1 + x2 - x6) * (x1 + x2 - x6) = upsX x1 x2 x6 := by unfold upsX; ring
  have hu2 : 4 * x1 * x3 - (x1 + x3 - x5) * (x1 + x3 - x5) = upsX x1 x3 x5 := by unfold upsX; ring
  have hlin : 2 * x1 * (x2 + x3 - 4) - (x1 + x2 - x6) * (x1 + x3 - x5) =
      deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * 4 := by unfold deltaX4; ring
  have hsq : Real.sqrt (upsX x1 x2 x6) * Real.sqrt (upsX x1 x3 x5) * Real.sqrt (1 / (1 + cTan)) =
      Real.sqrt (upsX x1 x2 x6 * upsX x1 x3 x5 / (cTan + 1)) := by
    rw [← Real.sqrt_mul (le_of_lt hu126), ← Real.sqrt_mul (mul_nonneg (le_of_lt hu126) (le_of_lt
      hu135))]
    congr 1; ring
  change 2 * x1 * (x2 + x3 - 4) - (x1 + x2 - x6) * (x1 + x3 - x5) -
    Real.sqrt (4 * x1 * x2 - (x1 + x2 - x6) * (x1 + x2 - x6)) *
    Real.sqrt (4 * x1 * x3 - (x1 + x3 - x5) * (x1 + x3 - x5)) *
    Real.sqrt (1 / (1 + cTan)) = 0 at hzero
  rw [hu1, hu2, hlin, hsq] at hzero
  rw [eq_div_iff (by positivity : (2 * x1 : ℝ) ≠ 0)]
  linarith

/-- Master IVT reduction for `#17 6404645741`: combines 3D `scout3d`, 4D `y42_4d`, 5D `d6y42`,
and 0-leaf spherical monotonicity to produce `close_lp829_core`'s disjunction. -/
theorem lp6404_ivt_disj
    {cTan cTau y1 y2 y3 y5 y6 : ℝ} (hc : 0 < cTan)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (htaum_eq : ∀ {t5 t6 : ℝ}, (301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10) → (2 ≤ t6 ∧ t6 ≤ 63 / 25) →
      x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 t5 t6) = 0 →
      taum y1 y2 y3 2 t5 t6 - cTau = scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 t5 t6))
    (hx4lb : ∀ t5 t6, (301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10) → (2 ≤ t6 ∧ t6 ≤ 63 / 25) →
      0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 t5 t6))
    (hscout3d : 0 < -x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 (301 / 100) 2) ∨
      0 < scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 (301 / 100) 2))
    (hy42_4d : ∀ t5, (301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10) →
      0 < x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 t5 2) ∨
      (0 < deltaXY (vec6 y1 y2 y3 2 t5 2) ∧ 0 < taum y1 y2 y3 2 t5 2 - cTau))
    (hd6y42 : ∀ t6, (2 ≤ t6 ∧ t6 ≤ 63 / 25) →
      0 < cleanDerivTarget 2 false 0 (vec6 y1 y2 y3 2 y5 t6)) :
    (0 < deltaXY (vec6 y1 y2 y3 2 y5 y6) ∧ 0 < taum y1 y2 y3 2 y5 y6 - cTau) ∨
      0 < scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
  have hu_eq : ∀ a b c : ℝ,
      4 * (a * a) * (b * b) - (a * a + b * b - c * c) * (a * a + b * b - c * c) =
        upsX (a * a) (b * b) (c * c) := fun a b c => by unfold upsX; ring
  rcases hscout3d with hlt0 | hpos0
  · -- x4*(301/100, 2) < 4
    by_cases h5ge : 0 ≤ x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 y5 2)
    · -- Case A: x4*(y5, 2) ≥ 4 ⇒ IVT gives t5* ∈ [301/100, y5] with x4*(t5*, 2) = 0
      let g5 : ℝ → ℝ := fun t => x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 t 2)
      have hg5_cont : ContinuousOn g5 (Set.Icc (301 / 100) y5) := by
        have hc' : Continuous g5 := by unfold g5 x4StarGtVal; dsimp only [vec6]; fun_prop
        exact hc'.continuousOn
      have h0mem : (0 : ℝ) ∈ Set.Icc (g5 (301 / 100)) (g5 y5) := ⟨by dsimp [g5]; linarith, h5ge⟩
      obtain ⟨t5, ht5_mem, ht5_zero⟩ := intermediate_value_Icc h5.1 hg5_cont h0mem
      have ht5_box : 301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10 := ⟨ht5_mem.1, le_trans ht5_mem.2 h5.2⟩
      have h4d := hy42_4d t5 ht5_box
      have htaum_t5 : 0 < taum y1 y2 y3 2 t5 2 - cTau := by
        rcases h4d with hgt | ⟨_, ht⟩
        · linarith [ht5_zero]
        · exact ht
      have hscout_t5 : 0 < scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 t5 2) := by
        rw [← htaum_eq ht5_box ⟨by norm_num, by norm_num⟩ ht5_zero]; exact htaum_t5
      have hm5 : scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 t5 2) ≤
          scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 2) := by
        refine scoutTaumVal_monoOn_y5 hc h1 h2 h3 (by linarith [ht5_mem.1]) ht5_mem.2 ?_ fun t ht =>
          ?_
        · rw [hu_eq]; exact upsX_pos_tri_sph h1 h2 ⟨by norm_num, by norm_num⟩
        · have ht_box : 301 / 100 ≤ t ∧ t ≤ 39 / 10 := ⟨le_trans ht5_mem.1 ht.1, le_trans ht.2 h5.2⟩
          exact ⟨by rw [hu_eq]; exact upsX_pos_tri_sph h1 h3 ⟨by linarith [ht_box.1], ht_box.2⟩,
            hx4lb t 2 ht_box ⟨by norm_num, by norm_num⟩⟩
      have hm6 : scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 2) ≤
          scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
        refine scoutTaumVal_monoOn_y6 hc h1 h2 h3 (by norm_num) h6.1 ?_ fun t ht => ?_
        · rw [hu_eq]; exact upsX_pos_tri_sph h1 h3 ⟨by linarith [h5.1], h5.2⟩
        · have ht_box : 2 ≤ t ∧ t ≤ 63 / 25 := ⟨ht.1, le_trans ht.2 h6.2⟩
          exact ⟨by rw [hu_eq]; exact upsX_pos_tri_sph h1 h2 ⟨by linarith [ht_box.1], by linarith
            [ht_box.2]⟩,
            hx4lb y5 t h5 ht_box⟩
      exact Or.inr (by linarith)
    · -- Case B: x4*(y5, 2) < 4 ⇒ y42_4d gives deltaY(2, y5, 2) > 0 ∧ taum(2, y5, 2) > cTau
      push Not at h5ge
      have h4d := hy42_4d y5 h5
      obtain ⟨hd2, htaum2⟩ : 0 < deltaXY (vec6 y1 y2 y3 2 y5 2) ∧ 0 < taum y1 y2 y3 2 y5 2 - cTau :=
        by
        rcases h4d with hgt | hok
        · linarith
        · exact hok
      have hd2' : 0 < deltaY y1 y2 y3 2 y5 2 := by simpa [deltaXY, deltaY, vec6] using hd2
      have hmono_y6_seg : ∀ b, (2 ≤ b ∧ b ≤ y6) → 0 < deltaY y1 y2 y3 2 y5 b →
          taum y1 y2 y3 2 y5 2 ≤ taum y1 y2 y3 2 y5 b := by
        intro b hb hdb
        have hmono := taumCombo_monoOn_y6 0 y1 y2 y3 2 y5 2 b
          (by linarith [h1.1]) (by linarith [h2.1]) (by linarith [h3.1]) (by norm_num) hb.1
          (fun c hc => by
            have hc_box : 2 ≤ c ∧ c ≤ 63 / 25 := ⟨hc.1, le_trans hc.2 (le_trans hb.2 h6.2)⟩
            -- Concavity of deltaX in x6 (via symmetry x1↔x3, x4↔x6)
            have hsym_del : ∀ z : ℝ, deltaY y1 y2 y3 2 y5 z =
                deltaX (y3 * y3) (y1 * y1) (y2 * y2) (z * z) (2 * 2) (y5 * y5) := fun z => by
              unfold deltaY deltaX; ring
            have hdel_c : 0 < deltaY y1 y2 y3 2 y5 c := by
              rw [hsym_del c]
              refine deltaX_concave_seg_sph (a := 2 * 2) (b := b * b)
                (mul_pos (by linarith [h3.1]) (by linarith [h3.1]))
                (mul_le_mul hc.1 hc.1 (by norm_num) (by linarith [hc.1]))
                (mul_le_mul hc.2 hc.2 (by linarith [hc.1]) (by linarith [hc.1, hc.2])) ?_ ?_
              · rw [← hsym_del 2]; exact hd2'
              · rw [← hsym_del b]; exact hdb
            exact ⟨hdel_c, upsX_pos_tri_sph h1 h2 ⟨by linarith [hc_box.1], by linarith [hc_box.2]⟩⟩)
          (fun c hc => by
            simpa [cleanDerivTarget, vec6] using
              hd6y42 c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) (le_trans hb.2 h6.2)⟩)
        have hle := hmono ⟨le_rfl, hb.1⟩ ⟨hb.1, le_rfl⟩ hb.1
        simpa using hle
      by_cases h6le : x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 y5 y6) ≤ 0
      · -- Subcase B1: x4*(y5, y6) ≤ 4 ⇒ deltaY(2, y5, y6) > 0 and taum increases along y6
        have hdy6 : 0 < deltaY y1 y2 y3 2 y5 y6 :=
          deltaY_y42_pos_of_x4StarGt_nonpos hc h1 h2 h3 h5 h6 h6le
        have htle := hmono_y6_seg y6 ⟨h6.1, le_rfl⟩ hdy6
        exact Or.inl ⟨by simpa [deltaXY, deltaY, vec6] using hdy6, by linarith⟩
      · -- Subcase B2: x4*(y5, y6) > 4 ⇒ IVT gives t6* ∈ [2, y6] with x4*(y5, t6*) = 0
        push Not at h6le
        let g6 : ℝ → ℝ := fun t => x4StarGtVal (1 / (1 + cTan)) 4 (vec6 y1 y2 y3 2 y5 t)
        have hg6_cont : ContinuousOn g6 (Set.Icc 2 y6) := by
          have hc' : Continuous g6 := by unfold g6 x4StarGtVal; dsimp only [vec6]; fun_prop
          exact hc'.continuousOn
        have h0mem : (0 : ℝ) ∈ Set.Icc (g6 2) (g6 y6) := ⟨le_of_lt h5ge, le_of_lt h6le⟩
        obtain ⟨t6, ht6_mem, ht6_zero⟩ := intermediate_value_Icc h6.1 hg6_cont h0mem
        have ht6_box : 2 ≤ t6 ∧ t6 ≤ 63 / 25 := ⟨ht6_mem.1, le_trans ht6_mem.2 h6.2⟩
        have hdt6 : 0 < deltaY y1 y2 y3 2 y5 t6 :=
          deltaY_y42_pos_of_x4StarGt_nonpos hc h1 h2 h3 h5 ht6_box (le_of_eq ht6_zero)
        have htle := hmono_y6_seg t6 ht6_mem hdt6
        have hscout_t6 : 0 < scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 t6) := by
          rw [← htaum_eq h5 ht6_box ht6_zero]; linarith
        have hm6 : scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 t6) ≤
            scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
          refine scoutTaumVal_monoOn_y6 hc h1 h2 h3 (by linarith [ht6_mem.1]) ht6_mem.2 ?_ fun t ht
            => ?_
          · rw [hu_eq]; exact upsX_pos_tri_sph h1 h3 ⟨by linarith [h5.1], h5.2⟩
          · have ht_box : 2 ≤ t ∧ t ≤ 63 / 25 := ⟨le_trans ht6_mem.1 ht.1, le_trans ht.2 h6.2⟩
            exact ⟨by rw [hu_eq]; exact upsX_pos_tri_sph h1 h2 ⟨by linarith [ht_box.1], by linarith
              [ht_box.2]⟩,
              hx4lb y5 t h5 ht_box⟩
        exact Or.inr (by linarith)
  · -- scoutTaumVal(301/100, 2) > 0 ⇒ spherical monotonicity gives scoutTaumVal(y5, y6) > 0
    have hge := scoutTaumVal_ge_3d (cTau := cTau) hc h1 h2 h3 h5 h6 hx4lb
    exact Or.inr (by linarith)

end Kepler.Nli.Tier1Diet.W64b5b
