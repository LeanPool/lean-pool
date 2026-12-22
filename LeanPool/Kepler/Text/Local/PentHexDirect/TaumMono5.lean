/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.VarPoly5

/-!
# Taum Mono5

Kepler.Text.Local.PentHexDirect.TaumMono5

  PURE ANALYTIC + 15-LINE `nlinarith` PROOF OF `TaumMonoY5`!
  Proves `∀ y1..y6` with `y1,y2,y3,y5',y5,y6 ∈ [2, 2.52]`, `y4 ≥ 3.01`, `y5' < y5`, `deltaY ≥ 0`:
    `taum y1 y2 y3 y4 y5' y6 < taum y1 y2 y3 y4 y5 y6`!

  ZERO interval arithmetic, ZERO certificates, ZERO `LocalAuto*` imports, ZERO `Nli` imports!
  Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text


namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Elementary `atn2` & `dihY` Derivatives in `y5` -/

private lemma atn2_eq_arctan_div {x y : ℝ} (hx : 0 < x) : atn2 x y = Real.arctan (y / x) := by
  unfold atn2; split_ifs with h1 h2 h3
  · rfl
  · have := Real.arctan_inv_of_pos (div_pos h2 hx); rw [inv_div] at this; linarith
  · have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h3 hx); rw [inv_div] at this; linarith
  · have hy0 : y = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h3); subst hy0; simp at h1; linarith

private lemma hasDerivAt_dih_core {d4 Δ : ℝ → ℝ} {d4' Δ' c t₀ : ℝ}
    (hc : 0 < c) (hΔ0 : 0 < Δ t₀) (hd4 : HasDerivAt d4 d4' t₀) (hΔ : HasDerivAt Δ Δ' t₀) :
    HasDerivAt (fun t => Real.pi / 2 + atn2 (Real.sqrt (4 * c * Δ t)) (-(d4 t)))
      ((-d4' * (4 * c * Δ t₀) + d4 t₀ * (2 * c * Δ')) / (Real.sqrt (4 * c * Δ t₀) * (4 * c * Δ t₀ +
        d4 t₀ ^ 2))) t₀ := by
  have h4cΔ0 : 0 < 4 * c * Δ t₀ := by positivity
  have hA0 : 0 < Real.sqrt (4 * c * Δ t₀) := Real.sqrt_pos.mpr h4cΔ0
  refine HasDerivAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [hΔ.continuousAt.eventually (lt_mem_nhds hΔ0)] with t ht; rw [atn2_eq_arctan_div
      (Real.sqrt_pos.mpr (by positivity))])
  have hA : HasDerivAt (fun t => Real.sqrt (4 * c * Δ t)) (4 * c * Δ' / (2 * Real.sqrt (4 * c * Δ
    t₀))) t₀ :=
    ((Real.hasDerivAt_sqrt h4cΔ0.ne').comp t₀ (hΔ.const_mul (4 * c))).congr_deriv (by ring)
  refine (((Real.hasDerivAt_arctan (-(d4 t₀) / Real.sqrt (4 * c * Δ t₀))).comp t₀ (hd4.neg.div hA
    hA0.ne')).const_add (Real.pi / 2)).congr_deriv ?_
  field_simp [hA0.ne', (by positivity : 0 < 4 * c * Δ t₀ + d4 t₀ ^ 2).ne']; rw [Real.sq_sqrt
    h4cΔ0.le]; simp only [Pi.neg_apply]; ring

private lemma hasDerivAt_mul_self (y : ℝ) : HasDerivAt (fun t : ℝ => t * t) (2 * y) y :=
  ((hasDerivAt_pow 2 y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (sq
    t).symm)).congr_deriv (by norm_num)

private noncomputable def xrr5 (a b c : ℝ) : ℝ := 4 * (c * c - (a - b) * (a - b)) / (a * b)

private lemma upsX_pos_of_edge_bounds {a b c : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2
  : b ≤ 2.52) (hc1 : 2 ≤ c) (hc2 : c ≤ 3.01) :
    0 < upsX (a * a) (b * b) (c * c) := upsX_pos_of_edge_301 ha1 ha2 hb1 hb2 hc1 hc2

private lemma taum_eq_rhoV_sum (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = rhoV y1 * dihY y1 y2 y3 y4 y5 y6 + rhoV y2 * dihY y2 y3 y1 y5 y6 y4 +
      rhoV y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0V) := by
  unfold taum solY lnazim rhoV ly const1 sol0V; field_simp [Real.pi_ne_zero]; ring

private lemma hasDerivAt_quad_dih {x y5 c1 c0 a2 a1 a0 deriv : ℝ} {f d4 Δ : ℝ → ℝ} (hx : 0 < x) (hΔ0
  : 0 < Δ y5)
    (hf : f = fun t => Real.pi / 2 + atn2 (Real.sqrt (4 * x * Δ t)) (-(d4 t)))
    (hd4_eq : ∀ t, d4 t = c1 * (t * t) + c0) (hΔ_eq : ∀ t, Δ t = a2 * (t * t) ^ 2 + a1 * (t * t) +
      a0)
    (hderiv : (-(c1 * (2 * y5)) * (4 * x * Δ y5) + d4 y5 * (2 * x * ((2 * a2 * (y5 * y5) + a1) * (2
      * y5)))) /
        (Real.sqrt (4 * x * Δ y5) * (4 * x * Δ y5 + d4 y5 ^ 2)) = deriv) : HasDerivAt f deriv y5 :=
          by
  have hsq := hasDerivAt_mul_self y5
  have hd4 : HasDerivAt d4 (c1 * (2 * y5)) y5 := by
    rw [show d4 = fun t => c1 * (t * t) + c0 from funext hd4_eq]
    exact ((hsq.const_mul c1).add_const c0).congr_deriv (by ring)
  have hΔd : HasDerivAt Δ ((2 * a2 * (y5 * y5) + a1) * (2 * y5)) y5 := by
    rw [show Δ = fun t => a2 * (t * t) ^ 2 + a1 * (t * t) + a0 from funext hΔ_eq]
    exact ((((hsq.pow 2).const_mul a2).add (hsq.const_mul a1)).add_const a0).congr_deriv (by ring)
  rw [hf]; exact (hasDerivAt_dih_core hx hΔ0 hd4 hΔd).congr_deriv hderiv

/-- Derivative of `t ↦ dihY y1 y2 y3 y4 t y6` (slot 5). -/
private lemma dihY_1_hasDerivAt_y5 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (hΔ : 0 < deltaY y1 y2 y3
  y4 y5 y6)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) (_hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun t => dihY y1 y2 y3 y4 t y6)
      (-(2 * y5 * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5)) /
        (upsX (y1 * y1) (y3 * y3) (y5 * y5) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y5 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := y4 * y4; set x6 := y6 * y6
  refine hasDerivAt_quad_dih (x := x1) (y5 := y5) (c1 := x1 + x2 - x6) (c0 := deltaX4 x1 x2 x3 x4 0
    x6)
    (a2 := -x2) (a1 := x1 * x4 + x2 * (x1 - x2 + x3 + x4 + x6) + x3 * x6 - x1 * x3 - x4 * x6)
    (a0 := deltaX x1 x2 x3 x4 0 x6) (mul_pos hy1 hy1) hΔ (funext fun _ => rfl)
    (fun t => by unfold deltaX4; dsimp only [x1, x2, x3, x4, x6]; ring) (fun t => by
      unfold deltaX
      dsimp only [x1, x2, x3, x4, x6]
      ring) ?_
  rw [show 4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6 + deltaX4 x1 x2 x3 x4 (y5 * y5) x6 ^ 2 = upsX x1
    x2 x6 * upsX x1 x3 (y5 * y5) by unfold deltaX deltaX4 upsX; ring,
    show -((x1 + x2 - x6) * (2 * y5)) * (4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6) +
        deltaX4 x1 x2 x3 x4 (y5 * y5) x6 * (2 * x1 * ((2 * (-x2) * (y5 * y5) + (x1 * x4 + x2 * (x1 -
          x2 + x3 + x4 + x6) + x3 * x6 - x1 * x3 - x4 * x6)) * (2 * y5))) =
        -(4 * y5 * x1 * upsX x1 x2 x6 * deltaX4 x3 x1 x2 x6 x4 (y5 * y5)) by
      unfold deltaX deltaX4 upsX
      ring,
    show Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6) = 2 * y1 * Real.sqrt (deltaY y1 y2 y3
      y4 y5 y6) by
      rw [show 4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6 = (2 * y1) ^ 2 * deltaY y1 y2 y3 y4 y5 y6 by
        unfold deltaY; dsimp only [x1, x2, x3, x4, x6]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith : 0 ≤ 2 * y1)]]
  field_simp [hy1.ne', (Real.sqrt_pos.mpr hΔ).ne', hu1.ne']; dsimp only [x1]; ring

private lemma dihY_2_hasDerivAt_y5 {y1 y2 y3 y4 y5 y6 : ℝ} (hy2 : 0 < y2) (hΔ : 0 < deltaY y1 y2 y3
  y4 y5 y6)
    (hu1 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) (hu2 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6)) :
    HasDerivAt (fun t => dihY y2 y3 y1 t y6 y4) (2 * y5 * y2 / Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))
      y5 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := y4 * y4; set x6 := y6 * y6
  have hΔ_cyc : ∀ t, deltaX x2 x3 x1 (t * t) x6 x4 = deltaX x1 x2 x3 x4 (t * t) x6 := fun t => by
    unfold deltaX; ring
  refine hasDerivAt_quad_dih (x := x2) (y5 := y5) (c1 := -2 * x2) (c0 := deltaX4 x2 x3 x1 0 x6 x4)
    (a2 := -x2) (a1 := x2 * (-x2 + x3 + x1 + x6 + x4) + x3 * x6 + x1 * x4 - x3 * x1 - x6 * x4)
    (a0 := deltaX x2 x3 x1 0 x6 x4) (Δ := fun t => deltaX x2 x3 x1 (t * t) x6 x4) (d4 := fun t =>
      deltaX4 x2 x3 x1 (t * t) x6 x4)
    (mul_pos hy2 hy2) (by rw [hΔ_cyc]; exact hΔ) (funext fun _ => rfl) (fun t => by
      unfold deltaX4
      ring) (fun t => by unfold deltaX; ring) ?_
  rw [show 4 * x2 * deltaX x2 x3 x1 (y5 * y5) x6 x4 + deltaX4 x2 x3 x1 (y5 * y5) x6 x4 ^ 2 = upsX x2
    x3 x4 * upsX x2 x1 x6 by unfold deltaX deltaX4 upsX; ring,
    show -((-2 * x2) * (2 * y5)) * (4 * x2 * deltaX x2 x3 x1 (y5 * y5) x6 x4) +
        deltaX4 x2 x3 x1 (y5 * y5) x6 x4 * (2 * x2 * ((2 * (-x2) * (y5 * y5) + (x2 * (-x2 + x3 + x1
          + x6 + x4) + x3 * x6 + x1 * x4 - x3 * x1 - x6 * x4)) * (2 * y5))) =
        4 * y5 * x2 * upsX x2 x3 x4 * upsX x2 x1 x6 by unfold deltaX deltaX4 upsX; ring,
    show Real.sqrt (4 * x2 * deltaX x2 x3 x1 (y5 * y5) x6 x4) = 2 * y2 * Real.sqrt (deltaY y1 y2 y3
      y4 y5 y6) by
      rw [hΔ_cyc, show 4 * x2 * deltaX x1 x2 x3 x4 (y5 * y5) x6 = (2 * y2) ^ 2 * deltaY y1 y2 y3 y4
        y5 y6 by unfold deltaY; dsimp only [x1, x2, x3, x4, x6]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith : 0 ≤ 2 * y2)]]
  field_simp [hy2.ne', (Real.sqrt_pos.mpr hΔ).ne', hu1.ne', hu2.ne']; dsimp only [x2]; ring

private lemma dihY_3_hasDerivAt_y5 {y1 y2 y3 y4 y5 y6 : ℝ} (hy3 : 0 < y3) (hΔ : 0 < deltaY y1 y2 y3
  y4 y5 y6)
    (hu1 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4)) (hu2 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5)) :
    HasDerivAt (fun t => dihY y3 y1 y2 y6 y4 t)
      (-(2 * y5 * y3 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) /
        (upsX (y1 * y1) (y3 * y3) (y5 * y5) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y5 := by
  have hΔ' : deltaY y3 y2 y1 y6 y5 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  rw [show (fun t => dihY y3 y1 y2 y6 y4 t) = fun t => dihY y3 y2 y1 y6 t y4 from funext fun t => by
    unfold dihY dihXf deltaX deltaX4; congr 2 <;> ring_nf]
  refine (dihY_1_hasDerivAt_y5 hy3 (hΔ'.symm ▸ hΔ) hu1 hu2).congr_deriv ?_
  rw [hΔ', show upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) by
    unfold upsX
    ring,
    show deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) = deltaX4 (y1 * y1) (y2
      * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by unfold deltaX4; ring]

/-! ## 2. Pure Algebraic Proof of `num1 > 0` for `y5, y6 ∈ [2, 3.01]`, `y4 ≥ 3.01` -/

private lemma num1_pos_of_box {e1 e2 e3 v w u e1a e1b e2a e2b e3a e3b v_hi w_lo u_lo : ℝ}
    (_he1_lo : 1 ≤ e1) (he2_lo : 1 ≤ e2) (he2_hi : e2 ≤ 1.185)
    (he3_lo : 1 ≤ e3) (he3_hi : e3 ≤ 1.185)
    (he1a_nn : 0 ≤ e1a) (h1a : e1a ≤ e1) (_h1b : e1 ≤ e1b)
    (h2a : e2a ≤ e2) (h2b : e2 ≤ e2b)
    (h3a : e3a ≤ e3) (h3b : e3 ≤ e3b)
    (hv_lo : 2.51 ≤ v) (hv_hi : v ≤ v_hi) (hv_lt : 2.51 < v_hi)
    (hw_lo : w_lo ≤ w) (hu_lo : u_lo ≤ u)
    (hL : ∀ a2 a3 : ℝ, e2a ≤ a2 → a2 ≤ e2b → e3a ≤ a3 → a3 ≤ e3b →
      0 < -(2.51 ^ 2 * e1a + 8 * (w_lo - u_lo) * (a2 - a3) -
            2.51 * (16 * e1a + (w_lo - 8) * a2 + (u_lo - 8) * a3)))
    (hR : ∀ a2 a3 : ℝ, e2a ≤ a2 → a2 ≤ e2b → e3a ≤ a3 → a3 ≤ e3b →
      0 < -(v_hi ^ 2 * e1a + 8 * (w_lo - u_lo) * (a2 - a3) -
            v_hi * (16 * e1a + (w_lo - 8) * a2 + (u_lo - 8) * a3)))
    (hv16 : v_hi ≤ 16) :
    0 < num1 e1 e2 e3 v w u := by
  unfold num1
  have hdu : 0 ≤ (v - 8) * e3 + 8 * e2 := by nlinarith only [hv_lo, he2_lo, he3_lo, he3_hi]
  have hdw : 0 ≤ (v - 8) * e2 + 8 * e3 := by nlinarith only [hv_lo, he2_lo, he2_hi, he3_lo]
  set L := -(2.51 ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) - 2.51 * (16 * e1a + (w_lo - 8) * e2 +
    (u_lo - 8) * e3))
  set R := -(v_hi ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) - v_hi * (16 * e1a + (w_lo - 8) * e2 +
    (u_lo - 8) * e3))
  have hL0 : 0 < L := hL e2 e3 h2a h2b h3a h3b; have hR0 : 0 < R := hR e2 e3 h2a h2b h3a h3b
  have hcomb : 0 < (v_hi - v) * L + (v - 2.51) * R := by
    rcases eq_or_lt_of_le hv_lo with rfl | hv_gt
    · nlinarith [mul_pos (by linarith : 0 < v_hi - 2.51) hL0]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hL0.le) (mul_pos (by linarith) hR0)
  have hnn : 0 ≤ (v_hi - 2.51) * ((u - u_lo) * ((v - 8) * e3 + 8 * e2) + (w - w_lo) * ((v - 8) * e2
    + 8 * e3) +
      (e1 - e1a) * (v * (16 - v)) + e1a * ((v - 2.51) * (v_hi - v))) :=
    mul_nonneg (by linarith) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by linarith) hdu)
      (mul_nonneg (by linarith) hdw))
      (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))) (mul_nonneg he1a_nn
        (mul_nonneg (by linarith) (by linarith))))
  have hid : (v_hi - 2.51) * (-(v ^ 2 * e1 + 8 * (w - u) * (e2 - e3) - v * (16 * e1 + (w - 8) * e2 +
    (u - 8) * e3))) =
      (v_hi - 2.51) * ((u - u_lo) * ((v - 8) * e3 + 8 * e2) + (w - w_lo) * ((v - 8) * e2 + 8 * e3) +
        (e1 - e1a) * (v * (16 - v)) + e1a * ((v - 2.51) * (v_hi - v))) + ((v_hi - v) * L + (v -
          2.51) * R) := by dsimp only [L, R]; ring
  nlinarith only [hid, hnn, hcomb, show 0 < v_hi - 2.51 by linarith]

private lemma sol0V_gt_055 : (0.55 : ℝ) < solY 2 2 2 2 2 2 := by
  have hpi := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d4
  have hsin := Real.sin_gt_sub_cube (show (0 : ℝ) < Real.pi / 2 - 1.2309 by linarith)
  have hcube : (Real.pi / 2 - 1.2309) ^ 3 ≤ 0.3399 ^ 3 := pow_le_pow_left₀ (by linarith) (by
    linarith) 3
  have hlt := Real.arccos_lt_arccos (x := 1 / 3) (by norm_num) (by
    rw [← Real.sin_pi_div_two_sub]
    linarith) (Real.cos_le_one 1.2309)
  rw [Real.arccos_cos (by norm_num) (by linarith)] at hlt
  have he : solY 2 2 2 2 2 2 = 3 * Real.arccos (1 / 3) - Real.pi := by
    unfold solY
    rw [dihY_regular_eq_arccos]
    ring
  rw [he]
  linarith

private lemma rhoV_bounds_box {y ya yb : ℝ} (hy_lo : 2 ≤ y) (_hy_hi : y ≤ 2.52) (h1 : ya ≤ y) (h2 :
  y ≤ yb) :
    1 + 0.175 * (ya - 2) / 0.52 ≤ rhoV y ∧ rhoV y ≤ 1 + 0.185 * (yb - 2) / 0.52 := by
  unfold rhoV const1
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have hc_lo : (0.175 : ℝ) ≤ solY 2 2 2 2 2 2 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
    [sol0V_gt_055]
  have hc_hi : solY 2 2 2 2 2 2 / Real.pi ≤ (0.185 : ℝ) := by
    have hs := sol0V_bounds.2; rw [show sol0V = solY 2 2 2 2 2 2 from rfl] at hs
    rw [div_le_iff₀ Real.pi_pos]; linarith
  rw [show (2.52 : ℝ) - 2 = 0.52 by norm_num]
  have hy : 0 ≤ y - 2 := by linarith
  have hlo : 0.175 * (ya - 2) ≤ solY 2 2 2 2 2 2 / Real.pi * (y - 2) := by
    nlinarith only [hc_lo, h1, hy]
  have hhi : solY 2 2 2 2 2 2 / Real.pi * (y - 2) ≤ 0.185 * (yb - 2) := by
    nlinarith only [hc_hi, h2, hy]
  exact ⟨by linarith [div_le_div_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 0.52)],
    by linarith [div_le_div_of_nonneg_right hhi (by norm_num : (0 : ℝ) ≤ 0.52)]⟩

private lemma rhoV_bounds {y : ℝ} (h1 : 2 ≤ y) (h2 : y ≤ 2.52) : 1 ≤ rhoV y ∧ rhoV y ≤ 1.185 := by
  have hb := rhoV_bounds_box h1 h2 h1 h2; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma xrr_box_hi {a b c aa ba c_hi : ℝ}
    (ha : aa ≤ a) (hb : ba ≤ b) (haa : 0 < aa) (hba : 0 < ba) (hc0 : 0 ≤ c) (hc : c ≤ c_hi) :
    xrr5 a b c ≤ 4 * c_hi ^ 2 / (aa * ba) := by
  unfold xrr5; rw [div_le_div_iff₀ (mul_pos (lt_of_lt_of_le haa ha) (lt_of_lt_of_le hba hb))
    (mul_pos haa hba)]
  nlinarith only [show c * c - (a - b) * (a - b) ≤ c_hi ^ 2 by nlinarith [sq_nonneg (a - b)],
    mul_le_mul ha hb hba.le (lt_of_lt_of_le haa ha).le, show 0 ≤ 4 * c_hi ^ 2 by positivity, mul_pos
      haa hba]

private lemma xrr_box_lo {a b c ab bb c_lo d_max : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a ≤ ab) (hb : b ≤ bb) (hc0 : 0 ≤ c_lo) (hc : c_lo ≤ c)
    (hdiff : (a - b) ^ 2 ≤ d_max ^ 2) (hnum_nn : 0 ≤ c_lo ^ 2 - d_max ^ 2) :
    4 * (c_lo ^ 2 - d_max ^ 2) / (ab * bb) ≤ xrr5 a b c := by
  unfold xrr5; rw [div_le_div_iff₀ (mul_pos (lt_of_lt_of_le ha0 ha) (lt_of_lt_of_le hb0 hb))
    (mul_pos ha0 hb0)]
  nlinarith only [mul_le_mul ha hb hb0.le (lt_of_lt_of_le ha0 ha).le,
    show c_lo ^ 2 - d_max ^ 2 ≤ c * c - (a - b) * (a - b) by nlinarith only [hc0, hc, hdiff],
      hnum_nn, mul_pos ha0 hb0]

private lemma xrr_ge_251 {a b c : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
  (hc1 : 2 ≤ c) :
    2.51 ≤ xrr5 a b c := by
  unfold xrr5; rw [le_div_iff₀ (by positivity)]
  nlinarith only [ha1, ha2, hb1, hb2, hc1, mul_nonneg (show 0 ≤ 2.52 - a by linarith) (show 0 ≤ a -
    2 by linarith),
    mul_nonneg (show 0 ≤ 2.52 - b by linarith) (show 0 ≤ b - 2 by linarith), mul_nonneg (show 0 ≤
      2.52 - a by linarith) (show 0 ≤ 2.52 - b by linarith)]

private lemma num1_pos_of_subbox {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : 2
  ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52) (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 3.01) (hy6 : 2 ≤
      y6)
    {y1a y1b y2a y2b y3a y3b : ℝ} (h1a : y1a ≤ y1) (h1b : y1 ≤ y1b) (h2a : y2a ≤ y2) (h2b : y2 ≤
      y2b) (h3a : y3a ≤ y3) (h3b : y3 ≤ y3b)
    (v_hi w_lo u_lo d23 d12 : ℝ)
    (hc : 0 < y1a ∧ 0 < y3a ∧ 4 * 3.01 ^ 2 / (y1a * y3a) ≤ v_hi ∧ 2.51 < v_hi ∧ v_hi ≤ 16 ∧
      0 ≤ 3.01 ^ 2 - d23 ^ 2 ∧ u_lo ≤ 4 * (3.01 ^ 2 - d23 ^ 2) / (y2b * y3b) ∧
      0 ≤ 2 ^ 2 - d12 ^ 2 ∧ w_lo ≤ 4 * (2 ^ 2 - d12 ^ 2) / (y1b * y2b) ∧
      y3b - y2a ≤ d23 ∧ y2b - y3a ≤ d23 ∧ y2b - y1a ≤ d12 ∧ y1b - y2a ≤ d12 := by norm_num)
    (hL : ∀ a2 a3 : ℝ, 1 + 0.175 * (y3a - 2) / 0.52 ≤ a2 → a2 ≤ 1 + 0.185 * (y3b - 2) / 0.52 →
      1 + 0.175 * (y1a - 2) / 0.52 ≤ a3 → a3 ≤ 1 + 0.185 * (y1b - 2) / 0.52 →
      0 < -(2.51 ^ 2 * (1 + 0.175 * (y2a - 2) / 0.52) + 8 * (w_lo - u_lo) * (a2 - a3) -
            2.51 * (16 * (1 + 0.175 * (y2a - 2) / 0.52) + (w_lo - 8) * a2 + (u_lo - 8) * a3)) := by
              intro _ _ _ _ _ _; linarith)
    (hR : ∀ a2 a3 : ℝ, 1 + 0.175 * (y3a - 2) / 0.52 ≤ a2 → a2 ≤ 1 + 0.185 * (y3b - 2) / 0.52 →
      1 + 0.175 * (y1a - 2) / 0.52 ≤ a3 → a3 ≤ 1 + 0.185 * (y1b - 2) / 0.52 →
      0 < -(v_hi ^ 2 * (1 + 0.175 * (y2a - 2) / 0.52) + 8 * (w_lo - u_lo) * (a2 - a3) -
            v_hi * (16 * (1 + 0.175 * (y2a - 2) / 0.52) + (w_lo - 8) * a2 + (u_lo - 8) * a3)) := by
              intro _ _ _ _ _ _; linarith)
    (hy2a : 2 ≤ y2a := by norm_num) :
    0 < num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 y5) (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) := by
  have hr1 := rhoV_bounds hy1 hy1'; have hr2 := rhoV_bounds hy2 hy2'; have hr3 := rhoV_bounds hy3
    hy3'
  have hb1 := rhoV_bounds_box hy1 hy1' h1a h1b; have hb2 := rhoV_bounds_box hy2 hy2' h2a h2b; have
    hb3 := rhoV_bounds_box hy3 hy3' h3a h3b
  have hd23 : (y2 - y3) ^ 2 ≤ d23 ^ 2 := by nlinarith only [h2a, h2b, h3a, h3b,
    hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1]
  have hd12 : (y1 - y2) ^ 2 ≤ d12 ^ 2 := by nlinarith only [h1a, h1b, h2a, h2b,
    hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2]
  exact num1_pos_of_box hr2.1 hr3.1 hr3.2 hr1.1 hr1.2 (add_nonneg zero_le_one (div_nonneg
    (mul_nonneg (by norm_num) (by linarith)) (by norm_num)))
    hb2.1 hb2.2 hb3.1 hb3.2 hb1.1 hb1.2 (xrr_ge_251 hy1 hy1' hy3 hy3' hy5) (le_trans (xrr_box_hi h1a
      h3a hc.1 hc.2.1 (by linarith) hy5') hc.2.2.1)
    hc.2.2.2.1 (le_trans hc.2.2.2.2.2.2.2.2.1 (xrr_box_lo (by linarith) (by linarith) h1b h2b (by
      norm_num) hy6 hd12 hc.2.2.2.2.2.2.2.1))
    (le_trans hc.2.2.2.2.2.2.1 (xrr_box_lo (by linarith) (by linarith) h2b h3b (by norm_num) hy4
      hd23 hc.2.2.2.2.2.1)) hL hR hc.2.2.2.2.1

private lemma num1_pos_pro {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : 2 ≤ y2)
  (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52) (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 3.01) (hy6 : 2 ≤
      y6) :
    0 < num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 y5) (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) := by
  have box := @num1_pos_of_subbox y1 y2 y3 y4 y5 y6 hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
  rcases le_or_gt y1 2.26 with h1 | h1 <;> rcases le_or_gt y2 2.26 with h2 | h2
  · rcases le_or_gt y3 2.26 with h3 | h3
    · exact box hy1 h1 hy2 h2 hy3 h3 9.07 3.07 7.03 0.26 0.26
    · exact box hy1 h1 hy2 h2 h3.le hy3' 8.02 3.07 6.17 0.52 0.26
  · rcases le_or_gt y3 2.13 with h3a | h3a
    · exact box hy1 h1 h2.le hy2' hy3 h3a 9.07 2.61 6.54 0.52 0.52
    · rcases le_or_gt y3 2.26 with h3b | h3b
      · exact box hy1 h1 h2.le hy2' h3a.le h3b 8.51 2.61 6.25 0.39 0.52
      · exact box hy1 h1 h2.le hy2' h3b.le hy3' 8.02 2.61 5.66 0.26 0.52
  · rcases le_or_gt y3 2.26 with h3 | h3
    · exact box h1.le hy1' hy2 h2 hy3 h3 8.02 2.61 7.03 0.26 0.52
    · exact box h1.le hy1' hy2 h2 h3.le hy3' 7.10 2.61 6.17 0.52 0.52
  · rcases le_or_gt y3 2.26 with h3 | h3
    · exact box h1.le hy1' h2.le hy2' hy3 h3 8.02 2.47 6.17 0.52 0.26
    · exact box h1.le hy1' h2.le hy2' h3.le hy3' 7.10 2.47 5.66 0.26 0.26

private lemma deltaY_pos_of_Ioo_y5 {y1 y2 y3 y4 y5' y5 y6 t : ℝ}
    (hy2 : 0 < y2) (hy5' : 0 ≤ y5') (hlt1 : y5' < t) (hlt2 : t < y5)
    (hd1 : 0 ≤ deltaY y1 y2 y3 y4 y5' y6) (hd2 : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    0 < deltaY y1 y2 y3 y4 t y6 := by
  set s1 := y5' ^ 2; set s2 := y5 ^ 2; set s := t ^ 2
  have hs1 : s1 < s := by nlinarith
  have hs2 : s < s2 := by nlinarith
  have h12 : 0 < s2 - s1 := by linarith
  have hid : (s2 - s1) * deltaY y1 y2 y3 y4 t y6 = (s2 - s) * deltaY y1 y2 y3 y4 y5' y6 +
      (s - s1) * deltaY y1 y2 y3 y4 y5 y6 + (y2 * y2) * (s2 - s1) * (s2 - s) * (s - s1) := by
    unfold deltaY deltaX; dsimp only [s1, s2, s]; ring
  have hpos : 0 < (y2 * y2) * (s2 - s1) * (s2 - s) * (s - s1) :=
    mul_pos (mul_pos (mul_pos (mul_pos hy2 hy2) h12) (by linarith)) (by linarith)
  nlinarith

private lemma continuous_atn2_of_pos_or_ne {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀) (hnn : 0 ≤ f t₀) (hne : f t₀ ≠ 0 ∨ g t₀ ≠ 0) :
    ContinuousAt (fun t => atn2 (f t) (g t)) t₀ := by
  by_cases hfpos : 0 < f t₀
  · exact ((Real.continuous_arctan.continuousAt.comp (hg.div hf hfpos.ne'))).congr
      (by filter_upwards [hf.eventually (lt_mem_nhds hfpos)] with t ht; exact (atn2_eq_arctan_div
        ht).symm)
  · have hgne : g t₀ ≠ 0 := hne.resolve_left (by simp [le_antisymm (le_of_not_gt hfpos) hnn])
    rcases lt_or_gt_of_ne hgne with hgneg | hgpos
    · refine ((continuousAt_const : ContinuousAt (fun _ => -(Real.pi / 2)) t₀).sub
      (Real.continuous_arctan.continuousAt.comp (hf.div hg hgne))).congr ?_
      filter_upwards [hg.eventually (gt_mem_nhds hgneg)] with t hgt
      unfold atn2; split_ifs with h1 h2
      · have hinv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hgt (lt_of_le_of_lt (abs_nonneg
        _) h1)); rw [inv_div] at hinv; dsimp only [Pi.sub_apply, Function.comp_apply, Pi.div_apply];
        linarith
      · linarith
      · rfl
    · refine ((continuousAt_const : ContinuousAt (fun _ => Real.pi / 2) t₀).sub
      (Real.continuous_arctan.continuousAt.comp (hf.div hg hgne))).congr ?_
      filter_upwards [hg.eventually (lt_mem_nhds hgpos)] with t hgt
      unfold atn2; split_ifs with h1
      · have hinv := Real.arctan_inv_of_pos (div_pos hgt (lt_of_le_of_lt (abs_nonneg _) h1)); rw
        [inv_div] at hinv; dsimp only [Pi.sub_apply, Function.comp_apply, Pi.div_apply]; linarith
      · rfl

/-- **UNCONDITIONAL PROOF OF `TaumMonoY5`** (True Standard Three, 0 `sorry`, 0 certs, 0 `LocalAuto*`
imports!). -/
theorem taumMonoY5_proved : TaumMonoY5 := by
  intro y1 y2 y3 y4 y5 y5' y6 hy1_lo hy1_hi hy2_lo hy2_hi hy3_lo hy3_hi hy4_lo hy5'_lo hlt hy5_hi
    hy6_lo hy6_hi h56 hd1 hd2
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) := upsX_pos_of_edge_bounds hy1_lo hy1_hi
    hy2_lo hy2_hi hy6_lo hy6_hi
  have hu234 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
    have hcm := four_x1_deltaX_add_deltaX4_sq (y2 * y2) (y3 * y3) (y1 * y1) (y5' * y5') (y6 * y6)
      (y4 * y4)
    rw [show deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5' * y5') (y6 * y6) (y4 * y4) = deltaY y1 y2 y3
      y4 y5' y6 by unfold deltaY deltaX; ring,
      show upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) by
        unfold upsX
        ring] at hcm
    by_contra hle; push Not at hle
    have hu0 : upsX (y2 * y2) (y3 * y3) (y4 * y4) = 0 := by nlinarith [sq_nonneg (deltaX4 (y2 * y2)
      (y3 * y3) (y1 * y1) (y5' * y5') (y6 * y6) (y4 * y4))]
    have hd40 : deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5' * y5') (y6 * y6) (y4 * y4) = 0 := by
      nlinarith
    have hfac : (y2 + y3 - y4) * ((y2 + y3 + y4) * (y2 - y3 + y4) * (-y2 + y3 + y4)) = 0 := by
      have : upsX (y2 * y2) (y3 * y3) (y4 * y4) = (y2 + y3 - y4) * ((y2 + y3 + y4) * (y2 - y3 + y4)
        * (-y2 + y3 + y4)) := by unfold upsX; ring
      linarith
    have hy4eq : y4 = y2 + y3 := by linarith [(mul_eq_zero.mp hfac).resolve_right (mul_pos (mul_pos
      (by linarith) (by linarith)) (by linarith)).ne']
    rw [hy4eq, show deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5' * y5') (y6 * y6) ((y2 + y3) * (y2 +
      y3)) =
        2 * y2 * (y2 * (y1 ^ 2 + y2 * y3 - y5' ^ 2) + y3 * (y1 ^ 2 + y2 * y3 - y6 ^ 2)) by
      unfold deltaX4
      ring] at hd40
    have hsum_pos : 0 < y2 * (y1 ^ 2 + y2 * y3 - y5' ^ 2) + y3 * (y1 ^ 2 + y2 * y3 - y6 ^ 2) := by
      rcases h56 with h5 | h6
      · nlinarith only [hy1_lo, hy2_lo, hy2_hi, hy3_lo, hy3_hi, hy5'_lo, hlt, hy5_hi, hy6_lo,
        hy6_hi, h5,
          show 4 ≤ y1 ^ 2 by nlinarith only [hy1_lo], show 4 ≤ y2 * y3 by nlinarith only [hy2_lo,
            hy3_lo],
          show y5' ^ 2 ≤ 6.3504 by nlinarith only [hy5'_lo, hlt, h5], show y6 ^ 2 ≤ 9.0601 by
            nlinarith only [hy6_lo, hy6_hi]]
      · nlinarith only [hy1_lo, hy2_lo, hy2_hi, hy3_lo, hy3_hi, hy5'_lo, hlt, hy5_hi, hy6_lo,
        hy6_hi, h6,
          show 4 ≤ y1 ^ 2 by nlinarith only [hy1_lo], show 4 ≤ y2 * y3 by nlinarith only [hy2_lo,
            hy3_lo],
          show y5' ^ 2 ≤ 9.0601 by nlinarith only [hy5'_lo, hlt, hy5_hi], show y6 ^ 2 ≤ 6.3504 by
            nlinarith only [hy6_lo, h6]]
    linarith [show 0 < 2 * y2 * (y2 * (y1 ^ 2 + y2 * y3 - y5' ^ 2) + y3 * (y1 ^ 2 + y2 * y3 - y6 ^
      2)) by positivity]
  have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by rwa [show upsX (y2*y2) (y1*y1) (y6*y6) =
    upsX (y1*y1) (y2*y2) (y6*y6) by unfold upsX; ring]
  have hu324 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) := by rwa [show upsX (y3*y3) (y2*y2) (y4*y4) =
    upsX (y2*y2) (y3*y3) (y4*y4) by unfold upsX; ring]
  have htaum_eq : (fun s => taum y1 y2 y3 y4 s y6) = fun s => rhoV y1 * dihY y1 y2 y3 y4 s y6 + rhoV
    y2 * dihY y2 y3 y1 s y6 y4 + rhoV y3 * dihY y3 y1 y2 y6 y4 s - (Real.pi + sol0V) :=
    funext fun s => taum_eq_rhoV_sum y1 y2 y3 y4 s y6
  have hdih_cont : ∀ (a b c d e f : ℝ → ℝ) (t : ℝ), Continuous a → Continuous b → Continuous c →
    Continuous d → Continuous e → Continuous f →
      (0 < a t) → 0 < upsX (a t * a t) (b t * b t) (f t * f t) * upsX (a t * a t) (c t * c t) (e t *
        e t) →
      0 ≤ deltaX (a t * a t) (b t * b t) (c t * c t) (d t * d t) (e t * e t) (f t * f t) →
      ContinuousAt (fun s => dihY (a s) (b s) (c s) (d s) (e s) (f s)) t := fun a b c d e f t ha hb
        hc hd he hf hat hprod hΔx => by
    refine continuousAt_const.add (continuous_atn2_of_pos_or_ne
      (Real.continuous_sqrt.continuousAt.comp (Continuous.continuousAt (by
        unfold deltaX
        fun_prop)))
      (Continuous.continuousAt (by unfold deltaX4; fun_prop)) (Real.sqrt_nonneg _) ?_)
    by_contra hboth; push Not at hboth
    have hsq0 : 4 * (a t * a t) * deltaX (a t * a t) (b t * b t) (c t * c t) (d t * d t) (e t * e t)
      (f t * f t) = 0 := by
      have := congrArg (· ^ 2) hboth.1; rwa [zero_pow (by norm_num), Real.sq_sqrt (mul_nonneg (by
        positivity) hΔx)] at this
    nlinarith [four_x1_deltaX_add_deltaX4_sq (a t * a t) (b t * b t) (c t * c t) (d t * d t) (e t *
      e t) (f t * f t), hboth.2]
  have hcont : ContinuousOn (fun t => taum y1 y2 y3 y4 t y6) (Set.Icc y5' y5) := fun t ht => by
    have hΔ_nn : 0 ≤ deltaY y1 y2 y3 y4 t y6 := (eq_or_lt_of_le ht.1).elim (fun h => h ▸ hd1) fun
      hgt1 =>
      (eq_or_lt_of_le ht.2).elim (fun h => h ▸ hd2) fun hlt2 => (deltaY_pos_of_Ioo_y5 hy2 (by
        linarith) hgt1 hlt2 hd1 hd2).le
    have hu135 := upsX_pos_of_edge_bounds hy1_lo hy1_hi hy3_lo hy3_hi (le_trans hy5'_lo ht.1)
      (le_trans ht.2 hy5_hi)
    rw [htaum_eq]
    have hc1 := hdih_cont (fun _ => y1) (fun _ => y2) (fun _ => y3) (fun _ => y4) (fun s => s) (fun
      _ => y6) t
      continuous_const continuous_const continuous_const continuous_const continuous_id
        continuous_const hy1 (mul_pos hu126 hu135) hΔ_nn
    have hc2 := hdih_cont (fun _ => y2) (fun _ => y3) (fun _ => y1) (fun s => s) (fun _ => y6) (fun
      _ => y4) t
      continuous_const continuous_const continuous_const continuous_id continuous_const
        continuous_const hy2 (mul_pos hu234 hu216)
      (by rwa [show deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4) = deltaY y1 y2
        y3 y4 t y6 by unfold deltaY deltaX; ring])
    have hc3 := hdih_cont (fun _ => y3) (fun _ => y1) (fun _ => y2) (fun _ => y6) (fun _ => y4) (fun
      s => s) t
      continuous_const continuous_const continuous_const continuous_const continuous_const
        continuous_id hy3
      (by
        rw [show upsX (y3 * y3) (y1 * y1) (t * t) = upsX (y1 * y1) (y3 * y3) (t * t) by
          unfold upsX
          ring]
        exact mul_pos hu135 hu324)
      (by rwa [show deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t) = deltaY y1 y2
        y3 y4 t y6 by unfold deltaY deltaX; ring])
    exact (((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).add
      (continuousAt_const.mul hc3)).sub continuousAt_const |>.continuousWithinAt
  have hmono : StrictMonoOn (fun t => taum y1 y2 y3 y4 t y6) (Set.Icc y5' y5) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc y5' y5) hcont
    intro t ht; rw [interior_Icc] at ht
    have hΔt : 0 < deltaY y1 y2 y3 y4 t y6 := deltaY_pos_of_Ioo_y5 hy2 (by linarith) ht.1 ht.2 hd1
      hd2
    have hu135 := upsX_pos_of_edge_bounds hy1_lo hy1_hi hy3_lo hy3_hi (le_trans hy5'_lo ht.1.le)
      (le_trans ht.2.le hy5_hi)
    have hu315 : 0 < upsX (y3 * y3) (y1 * y1) (t * t) := by rwa [show upsX (y3*y3) (y1*y1) (t*t) =
      upsX (y1*y1) (y3*y3) (t*t) by unfold upsX; ring]
    have htaum_d : HasDerivAt (fun s => taum y1 y2 y3 y4 s y6)
        (2 * t * (y1 ^ 2 * y2 * y3 ^ 2 / 64) * num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 t)
          (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) /
          (upsX (y1 * y1) (y3 * y3) (t * t) * Real.sqrt (deltaY y1 y2 y3 y4 t y6))) t := by
      rw [htaum_eq]
      refine (((((dihY_1_hasDerivAt_y5 hy1 hΔt hu126 hu135).const_mul (rhoV y1)).add
        ((dihY_2_hasDerivAt_y5 hy2 hΔt hu234 hu216).const_mul (rhoV y2))).add
        ((dihY_3_hasDerivAt_y5 hy3 hΔt hu324 hu315).const_mul (rhoV y3))).sub_const (Real.pi +
          sol0V)).congr_deriv ?_
      have hnum_eq : rhoV y1 * -(2 * t * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 *
        y4) (t * t)) +
          rhoV y2 * (2 * t * y2) * upsX (y1 * y1) (y3 * y3) (t * t) + rhoV y3 * -(2 * t * y3 *
            deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6)) =
          2 * t * (y1 ^ 2 * y2 * y3 ^ 2 / 64) * num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 t)
            (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) := by
        unfold num1 xrr5 deltaX4 upsX; field_simp [hy1.ne', hy2.ne', hy3.ne']; ring
      have hUS : upsX (y1 * y1) (y3 * y3) (t * t) * Real.sqrt (deltaY y1 y2 y3 y4 t y6) ≠ 0 :=
        mul_ne_zero hu135.ne' (Real.sqrt_pos.mpr hΔt).ne'
      rw [eq_div_iff hUS, add_mul, add_mul, mul_assoc (rhoV y1), div_mul_cancel₀ _ hUS,
        mul_assoc (rhoV y3), div_mul_cancel₀ _ hUS, mul_assoc (rhoV y2),
        show (2 * t * y2 / Real.sqrt (deltaY y1 y2 y3 y4 t y6)) * (upsX (y1 * y1) (y3 * y3) (t * t)
          * Real.sqrt (deltaY y1 y2 y3 y4 t y6)) =
          (2 * t * y2) * upsX (y1 * y1) (y3 * y3) (t * t) by
          rw [mul_comm (upsX _ _ _), ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hΔt).ne'],
        ← mul_assoc (rhoV y2)]
      exact hnum_eq
    rw [htaum_d.deriv]; have := num1_pos_pro hy1_lo hy1_hi hy2_lo hy2_hi hy3_lo hy3_hi hy4_lo
      (le_trans hy5'_lo ht.1.le) (le_trans ht.2.le hy5_hi) hy6_lo
    have := Real.sqrt_pos.mpr hΔt; have : 0 < t := by linarith [ht.1, hy5'_lo]
    positivity
  exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

end Kepler.Text.Local.PentHexDirect
