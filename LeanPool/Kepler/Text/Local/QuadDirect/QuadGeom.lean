/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.Azim
public import LeanPool.Kepler.Geom.Coplanar
public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Local.Scs.Defs
public import LeanPool.Kepler.Text.Trig.SphereKit

/-!
# Quad Geom

Kepler.Text.Local.QuadDirect.QuadGeom — Standalone 4-gon Geometry & Diagonal Split.

Imports ONLY `Kepler.Geom.*`, `Kepler.Text.Fan`, `Kepler.Text.LocalAuto1`, `Kepler.Text.SphereKit`.
ZERO imports from `LocalAuto2..38`, `LA35/*`, `LocalConcl/*`, `Planarity*`, `Conforming*`, or `Nli`.

Proves:
1. `solY_regular_eq_sol0` and `tau3_eq_taum` + `deltaY_nonneg_of_V3` + `dihV_eq_dihY`
2. `azim_add_of_le` and `azim_eq_dihV_of_le_pi`
3. `not_collinear3_of_quad_edges` (5-line dot-product non-antipodality for all 4-gon diagonals)
4. `convexLocalFan_card4_extract`: extracts cyclic 4-tuple `(v0, v1, v2, v3)` from
   `ConvexLocalFan V E FF` with `V.ncard = 4`, expressing `tauFun` explicitly
5. `quad_splits_and_lagrange`:
   exact 2-triangle diagonal splits AND 4-triangle Lagrange telescoping identity!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Complex


/-! ## 1. Elementary `atn2`, `dihY`, `solY`, `dihV`, `tau3 = taum` Bridge -/

private theorem atn2_pos_eq_arctan {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  unfold atn2; split_ifs with h1 h2 h3
  · rfl
  · have := Real.arctan_inv_of_pos (div_pos h2 hx); rw [inv_div] at this; linarith
  · have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h3 hx); rw [inv_div] at this; linarith
  · have : y = 0 := by linarith
    subst this; simp at h1; linarith

private theorem atn2_zero_sgn {y : ℝ} (hy : y ≠ 0) :
    atn2 0 y = if 0 < y then Real.pi / 2 else -(Real.pi / 2) := by
  unfold atn2; rcases lt_or_gt_of_ne hy with h | h <;> simp [abs_nonneg, h]

private theorem dihY_regular_eq_arccos :
    dihY 2 2 2 2 2 2 = Real.arccos (1 / 3 : ℝ) := by
  unfold dihY dihXf deltaX deltaX4
  norm_num only
  have hsq : Real.sqrt 2048 = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 32 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by
      norm_num)]
  rw [hsq, atn2_pos_eq_arctan (by positivity)]
  apply Real.injOn_cos
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (-16 / (32 * Real.sqrt 2))],
     by linarith [Real.arctan_lt_pi_div_two (-16 / (32 * Real.sqrt 2))]⟩
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [Real.cos_arccos (by norm_num) (by norm_num), add_comm, Real.cos_add_pi_div_two,
      Real.sin_arctan, show (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) by ring]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : Real.sqrt (1 + (-(1 / (2 * Real.sqrt 2))) ^ 2) = 3 / (2 * Real.sqrt 2) := by
    rw [show 1 + (-(1 / (2 * Real.sqrt 2))) ^ 2 = (3 / (2 * Real.sqrt 2)) ^ 2 by
      field_simp [hs2.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
      Real.sqrt_sq (by positivity)]
  rw [hden]; field_simp [hs2.ne']

theorem solY_regular_eq_sol0 : solY 2 2 2 2 2 2 = sol0 := by
  unfold solY sol0; rw [dihY_regular_eq_arccos]; ring

theorem const1_eq_sol0_div_pi : const1 = sol0 / Real.pi := by
  unfold const1; rw [solY_regular_eq_sol0]

theorem taum_eq_rho_dihY (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 =
      rho y1 * dihY y1 y2 y3 y4 y5 y6 + rho y2 * dihY y2 y3 y1 y5 y6 y4 +
      rho y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) := by
  unfold taum solY lnazim rho ly
  rw [const1_eq_sol0_div_pi, show (2 : ℝ) * h0 - 2 = 2.52 - 2 by unfold h0; norm_num]
  field_simp [Real.pi_ne_zero]; ring

/-! ## 2. Vector Dot-Product Identity: `dihV = dihY` and `deltaY ≥ 0` -/

private theorem dot_eq_dist_sq (a b : V3) :
    2 * (a ⬝ᵥ b) = ‖a‖ ^ 2 + ‖b‖ ^ 2 - dist a b ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_dot, norm_sq_eq_dot, norm_sq_eq_dot]
  have hsub : ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl
  rw [hsub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (b : Fin 3 → ℝ) (a : Fin
    3 → ℝ)]
  ring

private theorem deltaX4_eq_four_proj_dot (a b c : V3) :
    let vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
    let vbp : V3 := (a ⬝ᵥ a) • c - (c ⬝ᵥ a) • a
    4 * (vap ⬝ᵥ vbp) =
      ‖a‖ ^ 2 * deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖)
        (dist b c * dist b c) (dist a c * dist a c) (dist a b * dist a b) := by
  intro vap vbp
  have hdot : vap ⬝ᵥ vbp = (a ⬝ᵥ a) * ((a ⬝ᵥ a) * (b ⬝ᵥ c) - (a ⬝ᵥ b) * (a ⬝ᵥ c)) := by
    change (((a ⬝ᵥ a) • (b : Fin 3 → ℝ) - (b ⬝ᵥ a) • (a : Fin 3 → ℝ)) ⬝ᵥ
          ((a ⬝ᵥ a) • (c : Fin 3 → ℝ) - (c ⬝ᵥ a) • (a : Fin 3 → ℝ))) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm _ (a : Fin 3 → ℝ)]
    ring
  have ha : a ⬝ᵥ a = ‖a‖ ^ 2 := (norm_sq_eq_dot a).symm
  have hab : a ⬝ᵥ b = (‖a‖ ^ 2 + ‖b‖ ^ 2 - dist a b ^ 2) / 2 := by linarith [dot_eq_dist_sq a b]
  have hac : a ⬝ᵥ c = (‖a‖ ^ 2 + ‖c‖ ^ 2 - dist a c ^ 2) / 2 := by linarith [dot_eq_dist_sq a c]
  have hbc : b ⬝ᵥ c = (‖b‖ ^ 2 + ‖c‖ ^ 2 - dist b c ^ 2) / 2 := by linarith [dot_eq_dist_sq b c]
  rw [hdot, ha, hab, hac, hbc]; unfold deltaX4; ring

private theorem upsX_eq_four_proj_norm_sq (a b : V3) :
    let vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
    4 * (vap ⬝ᵥ vap) = ‖a‖ ^ 2 * upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) := by
  intro vap
  have h := deltaX4_eq_four_proj_dot a b b
  dsimp only at h
  have hud : deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖b‖ * ‖b‖)
      (dist b b * dist b b) (dist a b * dist a b) (dist a b * dist a b) =
      upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) := by
    rw [dist_self]; unfold deltaX4 upsX; ring
  rwa [hud] at h

theorem upsX_pos_of_not_collinear3 {a b : V3} (ha : a ≠ 0) (hnc : ¬ Collinear3 0 a b) :
    0 < upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) := by
  set vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
  have hne : vap ≠ 0 := fun h0 => hnc <| (collinear3_iff_smul ha).mpr ⟨(b ⬝ᵥ a) / (a ⬝ᵥ a), by
    have haa : a ⬝ᵥ a ≠ 0 := by rw [← norm_sq_eq_dot]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have h1 : (a ⬝ᵥ a) • b = (b ⬝ᵥ a) • a := sub_eq_zero.mp h0
    simpa [sub_zero] using (show b = ((b ⬝ᵥ a) / (a ⬝ᵥ a)) • a by rw [div_eq_inv_mul, mul_smul, ←
      h1, inv_smul_smul₀ haa])⟩
  have hpos : 0 < vap ⬝ᵥ vap := by rw [← norm_sq_eq_dot]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  nlinarith [upsX_eq_four_proj_norm_sq a b, hpos, sq_pos_of_pos (norm_pos_iff.mpr ha)]

theorem deltaY_nonneg_of_V3 (a b c : V3) (ha : a ≠ 0) :
    0 ≤ deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  set vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
  set vbp : V3 := (a ⬝ᵥ a) • c - (c ⬝ᵥ a) • a
  have hcs : (vap ⬝ᵥ vbp) ^ 2 ≤ (vap ⬝ᵥ vap) * (vbp ⬝ᵥ vbp) := by
    have h1 := abs_real_inner_le_norm vap vbp
    have h2 : (inner ℝ vap vbp) ^ 2 ≤ (‖vap‖ * ‖vbp‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by
        linarith [abs_nonneg (inner ℝ vap vbp), norm_nonneg vap, norm_nonneg vbp]) h1
    rwa [inner_eq_dot, mul_pow, norm_sq_eq_dot, norm_sq_eq_dot] at h2
  have hcm : 4 * (‖a‖ * ‖a‖) * deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) +
      deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖)
        (dist b c * dist b c) (dist a c * dist a c) (dist a b * dist a b) ^ 2 =
      upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) *
      upsX (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (dist a c * dist a c) := by
    unfold deltaY deltaX deltaX4 upsX
    ring
  have hmul : ‖a‖ ^ 4 * (4 * (‖a‖ * ‖a‖) * deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b)) =
      16 * ((vap ⬝ᵥ vap) * (vbp ⬝ᵥ vbp) - (vap ⬝ᵥ vbp) ^ 2) := by
    have h1 : (4 * (vap ⬝ᵥ vap)) * (4 * (vbp ⬝ᵥ vbp)) - (4 * (vap ⬝ᵥ vbp)) ^ 2 =
        ‖a‖ ^ 4 * (upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) *
          upsX (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (dist a c * dist a c) -
          deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖)
            (dist b c * dist b c) (dist a c * dist a c) (dist a b * dist a b) ^ 2) := by
      rw [upsX_eq_four_proj_norm_sq a b, upsX_eq_four_proj_norm_sq a c, deltaX4_eq_four_proj_dot a b
        c]; ring
    linear_combination -h1 + ‖a‖ ^ 4 * hcm
  have ha6 : 0 < ‖a‖ ^ 4 * (4 * (‖a‖ * ‖a‖)) := by have := norm_pos_iff.mpr ha; positivity
  nlinarith

theorem dihV_eq_dihY {a b c : V3} (ha : a ≠ 0)
    (hnc1 : ¬ Collinear3 0 a b) (hnc2 : ¬ Collinear3 0 a c) :
    dihV 0 a b c = dihY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  set x1 := ‖a‖ * ‖a‖; set x2 := ‖b‖ * ‖b‖; set x3 := ‖c‖ * ‖c‖
  set x4 := dist b c * dist b c; set x5 := dist a c * dist a c; set x6 := dist a b * dist a b
  set Δ := deltaX x1 x2 x3 x4 x5 x6; set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  set u1 := upsX x1 x2 x6; set u2 := upsX x1 x3 x5
  have hu1 := upsX_pos_of_not_collinear3 ha hnc1
  have hu2 := upsX_pos_of_not_collinear3 ha hnc2
  have hΔnn : 0 ≤ Δ := deltaY_nonneg_of_V3 a b c ha
  have hx1 : 0 < x1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr ha)
  have hcm : 4 * x1 * Δ + d4 ^ 2 = u1 * u2 := by unfold Δ d4 u1 u2 deltaX deltaX4 upsX; ring
  have hdihV : dihV 0 a b c = Real.arccos (d4 / Real.sqrt (u1 * u2)) := by
    unfold dihV arcV; simp only [sub_zero, dist_zero_right]
    set vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
    set vbp : V3 := (a ⬝ᵥ a) • c - (c ⬝ᵥ a) • a
    have hnorm_p : ∀ {v : V3} {u : ℝ}, 0 < u → 4 * (v ⬝ᵥ v) = ‖a‖ ^ 2 * u → ‖v‖ = ‖a‖ * Real.sqrt u
      / 2 :=
      fun {v} {u} hu hv => by
        have hsq : ‖v‖ ^ 2 = (‖a‖ * Real.sqrt u / 2) ^ 2 := by
          rw [norm_sq_eq_dot, div_pow, mul_pow, Real.sq_sqrt hu.le]; linarith
        exact (sq_eq_sq₀ (norm_nonneg v) (by positivity)).mp hsq
    have hnv := hnorm_p hu1 (upsX_eq_four_proj_norm_sq a b)
    have hnw := hnorm_p hu2 (upsX_eq_four_proj_norm_sq a c)
    rw [show (vbp.ofLp - WithLp.ofLp (0 : V3)) = vbp.ofLp by simp, hnv, hnw, Real.sqrt_mul hu1.le]
    have hdot : vap ⬝ᵥ vbp = ‖a‖ ^ 2 * d4 / 4 := by linarith [deltaX4_eq_four_proj_dot a b c]
    congr 1; simp only [u1, u2, x1, x2, x3, x5, x6, sq] at *
    rw [hdot]; field_simp [norm_ne_zero_iff.mpr ha, (Real.sqrt_pos.mpr hu1).ne', (Real.sqrt_pos.mpr
      hu2).ne']; ring
  rw [hdihV]
  have hu1_sq : u1 = upsX (‖a‖ ^ 2) (‖b‖ ^ 2) (dist a b ^ 2) := by simp only [u1, x1, x2, x6, sq]
  have hu2_sq : u2 = upsX (‖a‖ ^ 2) (‖c‖ ^ 2) (dist a c ^ 2) := by simp only [u2, x1, x3, x5, sq]
  change Real.arccos (d4 / Real.sqrt (u1 * u2)) = Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * Δ)) (-d4)
  rcases eq_or_lt_of_le hΔnn with hΔ0 | hΔpos
  · have hd4sq : d4 ^ 2 = u1 * u2 := by rw [← hΔ0] at hcm; linarith
    have hsq0 : Real.sqrt (4 * x1 * Δ) = 0 := by rw [← hΔ0]; simp
    have hd4ne : d4 ≠ 0 := fun h => by rw [h] at hd4sq; nlinarith [mul_pos hu1 hu2]
    rw [hsq0, atn2_zero_sgn (neg_ne_zero.mpr hd4ne)]
    rcases lt_or_gt_of_ne hd4ne with hd4neg | hd4pos
    · have hrt : Real.sqrt (u1 * u2) = -d4 := by rw [← hd4sq, Real.sqrt_sq_eq_abs, abs_of_neg
      hd4neg]
      rw [hrt, div_neg_self hd4neg.ne, Real.arccos_neg_one]; simp only [neg_pos.mpr hd4neg,
        ↓reduceIte]; ring
    · have hrt : Real.sqrt (u1 * u2) = d4 := by rw [← hd4sq, Real.sqrt_sq hd4pos.le]
      rw [hrt, div_self hd4pos.ne', Real.arccos_one]; simp only [not_lt.mpr (neg_nonpos.mpr
        hd4pos.le), ↓reduceIte]; ring
  · set A := Real.sqrt (4 * x1 * Δ)
    have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
    rw [atn2_pos_eq_arctan hApos]
    apply Real.injOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (-d4 / A)],
        by linarith [Real.arctan_lt_pi_div_two (-d4 / A)]⟩
    have hbd : |d4 / Real.sqrt (u1 * u2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos hu1 hu2)), div_le_one (Real.sqrt_pos.mpr
        (mul_pos hu1 hu2)),
          ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [hcm, hx1, hΔpos])
    rw [Real.cos_arccos (neg_le_of_abs_le hbd) (le_of_abs_le hbd), add_comm,
      Real.cos_add_pi_div_two, Real.sin_arctan]
    have hAsq : A ^ 2 = 4 * x1 * Δ := Real.sq_sqrt (by positivity)
    have h1 : 1 + (-d4 / A) ^ 2 = (u1 * u2) / A ^ 2 := by field_simp [hApos.ne']; nlinarith [hAsq,
      hcm]
    rw [h1, Real.sqrt_div (mul_pos hu1 hu2).le, Real.sqrt_sq hApos.le]
    field_simp [hApos.ne', (Real.sqrt_pos.mpr (mul_pos hu1 hu2)).ne']
    rw [hu1_sq, hu2_sq]

theorem tau3_eq_taum {a b c : V3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h12 : ¬ Collinear3 0 a b) (h23 : ¬ Collinear3 0 b c) (h31 : ¬ Collinear3 0 c a) :
    tau3 a b c = taum ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have hswap : ∀ {x y : V3}, ¬ Collinear3 0 x y → ¬ Collinear3 0 y x := fun h h' =>
    h (by simpa [Collinear3, Set.pair_comm] using h')
  unfold tau3
  rw [taum_eq_rho_dihY, dihV_eq_dihY ha h12 (hswap h31), dihV_eq_dihY hb h23 (hswap h12),
      dihV_eq_dihY hc h31 (hswap h23), dist_comm c a, dist_comm c b, dist_comm b a]

/-! ## 3. General Azimuth Additivity & `azim = dihV` for `azim ≤ π` -/

private theorem exp_pos_mul_eq_q {r1 r2 θ1 θ2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : (r1 : ℂ) * Complex.exp ((θ1 : ℂ) * I) = (r2 : ℂ) * Complex.exp ((θ2 : ℂ) * I)) :
    Complex.exp ((θ1 : ℂ) * I) = Complex.exp ((θ2 : ℂ) * I) := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1, abs_of_pos hr2,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  rw [hn] at h; exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr2.ne') h

private theorem azim_frame_spec_q {v w w1 w2 : V3}
    (h1 : ¬ Collinear3 v w w1) (h2 : ¬ Collinear3 v w w2)
    {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3)
    (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v) :
    ∃ ψ r1 r2 : ℝ, 0 < r1 ∧ 0 < r2 ∧
      zOf e1 e2 (w1 - v) = (r1 : ℂ) * Complex.exp ((ψ : ℂ) * I) ∧
      zOf e1 e2 (w2 - v) = (r2 : ℂ) * Complex.exp (((ψ + azim v w w1 w2 : ℝ) : ℂ) * I) := by
  obtain ⟨-, -, _, _, hframes⟩ := azim_master v w w1 w2
  obtain ⟨ψ, r1, r2, rep1, rep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
  exact ⟨ψ, r1, r2, hr1 h1, hr2 h2, zOf_of_rep he hax rep1, zOf_of_rep he hax rep2⟩

theorem azim_add_of_le {v w w1 u w2 : V3} (hw : w ≠ v)
    (h1 : ¬ Collinear3 v w w1) (hu : ¬ Collinear3 v w u) (h2 : ¬ Collinear3 v w w2)
    (hle : azim v w w1 u ≤ azim v w w1 w2) :
    azim v w w1 w2 = azim v w w1 u + azim v w u w2 := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hw)
  have hax : (w - v : V3) = dist w v • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ, r1, ru, hr1, hru, hz1, hzu⟩ := azim_frame_spec_q h1 hu hon hax hw
  obtain ⟨ψ2, r1', r2, hr1', hr2, hz1', hz2⟩ := azim_frame_spec_q h1 h2 hon hax hw
  obtain ⟨ψ', ru', r2', hru', hr2', hzu', hz2'⟩ := azim_frame_spec_q hu h2 hon hax hw
  have hψ1 := exp_pos_mul_eq_q hr1 hr1' (hz1.symm.trans hz1')
  have hE2 := exp_pos_mul_eq_q hru hru' (hzu.symm.trans hzu')
  have hE1' := exp_pos_mul_eq_q hr2 hr2' (hz2.symm.trans hz2')
  have hexp_add : ∀ a b : ℝ, Complex.exp (((a + b : ℝ) : ℂ) * I) =
      Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I) := fun a b => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hexp_add, hexp_add] at hE1'; rw [hexp_add] at hE2; rw [← hψ1, ← hE2] at hE1'
  have hE3 : Complex.exp ((azim v w w1 w2 : ℂ) * I) =
      Complex.exp (((azim v w w1 u + azim v w u w2 : ℝ) : ℂ) * I) :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [hE1', mul_assoc, ← hexp_add])
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  have hre : azim v w w1 w2 = azim v w w1 u + azim v w u w2 + n * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
        Complex.im_ofNat] at him
    linarith
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hpi, azim_lt_two_pi v w u w2, hle]
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hpi, azim_nonneg v w w1 u, azim_nonneg v w u w2, azim_lt_two_pi v w w1 w2]
  rw [hn0] at hre; simpa using hre

theorem azim_eq_dihV_of_le_pi {v w v1 v2 : V3}
    (h1 : ¬ Collinear3 v w v1) (h2 : ¬ Collinear3 v w v2)
    (hle : azim v w v1 v2 ≤ Real.pi) :
    azim v w v1 v2 = dihV v w v1 v2 := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact azim_dihv_same h1 h2 hlt
  · have hc := azim_dihv_compl h1 h2 (le_of_eq heq.symm); linarith

/-! ## 4. Non-Antipodality of 4-gon Diagonals (5-Line Dot-Product Proof) -/

theorem not_collinear3_of_quad_edges {a b c : V3}
    (ha_lo : 2 ≤ ‖a‖) (_hb_lo : 2 ≤ ‖b‖) (hc_lo : 2 ≤ ‖c‖)
    (ha_hi : ‖a‖ ≤ 2 * h0) (hc_hi : ‖c‖ ≤ 2 * h0)
    (hab : dist a b ≤ Real.sqrt 8) (hbc : dist b c ≤ 2 * h0) (hac : 2 * h0 ≤ dist a c) :
    ¬ Collinear3 0 a c := by
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha_lo; linarith
  intro hcol
  obtain ⟨t, ht⟩ := (collinear3_iff_smul ha0).mp hcol
  have hc_eq : c = t • a := by simpa [sub_zero] using ht
  rcases le_or_gt 0 t with ht0 | _
  · have hcn : ‖c‖ = t * ‖a‖ := by rw [hc_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hdc : dist a c = |1 - t| * ‖a‖ := by
      rw [dist_eq_norm, hc_eq, show a - t • a = (1 - t) • a by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
    have hdiff : |1 - t| * ‖a‖ = |‖a‖ - ‖c‖| := by
      rw [hcn, show ‖a‖ - t * ‖a‖ = (1 - t) * ‖a‖ by ring, abs_mul, abs_of_nonneg (norm_nonneg a)]
    rw [hdiff] at hdc
    have hbound : |‖a‖ - ‖c‖| ≤ 2 * h0 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold h0 at *; linarith
  · have hdot1 : 0 ≤ a ⬝ᵥ b := by
      have hsq : dist a b ^ 2 ≤ 8 := by
        nlinarith [dist_nonneg (x := a) (y := b), Real.sqrt_nonneg 8,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      nlinarith [dot_eq_dist_sq a b]
    have hdot2 : 0 < b ⬝ᵥ c := by
      have hsq : dist b c ^ 2 ≤ (2 * h0) ^ 2 := sq_le_sq' (by
        unfold h0
        linarith [dist_nonneg (x := b) (y := c)]) hbc
      unfold h0 at hsq; nlinarith [dot_eq_dist_sq b c]
    have hdot3 : b ⬝ᵥ c = t * (a ⬝ᵥ b) := by
      rw [hc_eq]
      change (b : Fin 3 → ℝ) ⬝ᵥ (t • (a : Fin 3 → ℝ)) = _
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    nlinarith

/-! ## 5. Cyclic 4-Vertex Extraction from `ConvexLocalFan V E FF` (`V.ncard = 4`) -/

private theorem mem_dart1_endpoints {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V ∧ d.1 ≠ d.2 := by
  have he : {d.1, d.2} ∈ E := hd
  refine ⟨hfan.1 (Set.mem_sUnion.mpr ⟨_, he, by simp⟩), hfan.1 (Set.mem_sUnion.mpr ⟨_, he, by
    simp⟩), fun h => ?_⟩
  have hg := hfan.2.1 {d.1, d.2} he
  have hcard : ({d.1, d.2} : Set V3).ncard = 2 := by rw [Set.ncard_eq_toFinset_card _ hg.1]; exact
    hg.2
  rw [h, Set.pair_eq_singleton, Set.ncard_singleton] at hcard; omega

private theorem sigmaFan_of_two {V : Set V3} {E : Set (Set V3)} (_hfan : FAN 0 V E)
    {v u w : V3} (hne : u ≠ w) (hee : ee v E = {u, w}) :
    sigmaFan 0 Set.univ E v u = w := by
  have hse : setOfEdge v Set.univ E = ee v E := by ext z; simp [setOfEdge, ee]
  unfold sigmaFan; rw [hse, hee]
  simp only [show ({u, w} : Set V3) ≠ {u} from fun h => absurd (Set.mem_singleton_iff.mp (h ▸
    Set.mem_insert_of_mem u rfl)) hne.symm, ↓reduceIte]
  have hspec := Classical.epsilon_spec (p := fun z => z ∈ ({u, w} : Set V3) ∧ z ≠ u ∧
      ∀ z1 ∈ ({u, w} : Set V3), z1 ≠ u → azim 0 v u z ≤ azim 0 v u z1)
    ⟨w, by simp, hne.symm, fun z1 hz1 hz1ne => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
      rcases hz1 with rfl | rfl
      · exact (hz1ne rfl).elim
      · rfl⟩
  rcases Set.mem_insert_iff.mp hspec.1 with hzu | hzw
  · exact (hspec.2.1 hzu).elim
  · exact Set.mem_singleton_iff.mp hzw

private theorem dart1_ncard_eq_two_mul_V {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hdeg : ∀ u ∈ V, (ee u E).ncard = 2) :
    (dart1OfFan V E).ncard = 2 * V.ncard := by
  have hfinV := hfan.2.2.1.1; have hfinD := finite_dart1_fan hfan
  have hbi : hfinD.toFinset = hfinV.toFinset.biUnion (fun u =>
      (hfinV.subset (fun w (hw : w ∈ ee u E) =>
        hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))).toFinset.map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun hab => ⟨a, (mem_dart1_endpoints hfan hab).1, b, hab, rfl⟩,
      fun ⟨_, _, _, hw, h⟩ => by cases h; exact hw⟩
  rw [Set.ncard_eq_toFinset_card _ hfinD, Set.ncard_eq_toFinset_card _ hfinV, hbi,
    Finset.card_biUnion]
  · calc ∑ u ∈ hfinV.toFinset, _ = ∑ _ ∈ hfinV.toFinset, 2 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.card_map, ← Set.ncard_eq_toFinset_card (ee u E) _]
          exact hdeg u (hfinV.mem_toFinset.mp hu)
      _ = 2 * hfinV.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨_, -, rfl⟩ := hp1; obtain ⟨_, -, h2⟩ := hp2
    exact hne (Prod.mk.inj h2).1.symm

/-- Core extraction: any 4-vertex `ConvexLocalFan V E FF` yields 4 pairwise distinct
vertices `(v0, v1, v2, v3)` in cyclic face order with explicit edges, non-edges,
convex wedges, and `tauFun`. -/
theorem convexLocalFan_card4_extract {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hcard : V.ncard = 4) :
    ∃ v0 v1 v2 v3 : V3,
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧ V = {v0, v1, v2, v3} ∧
      ({v0, v1} ∈ E ∧ {v1, v2} ∈ E ∧ {v2, v3} ∈ E ∧ {v3, v0} ∈ E) ∧ ({v0, v2} ∉ E ∧ {v1, v3} ∉ E) ∧
      (¬ Collinear3 0 v0 v1 ∧ ¬ Collinear3 0 v1 v2 ∧ ¬ Collinear3 0 v2 v3 ∧ ¬ Collinear3 0 v3 v0) ∧
      (azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3) ∧
      (azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈ wedgeGe 0 v1 v2 v0) ∧
      (azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1) ∧
      (azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈ wedgeGe 0 v3 v0 v2) ∧
      tauFun V E FF = rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
        rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) := by
  obtain ⟨⟨hfan, x0, hx0D, hFFeq, hdih, hdeg⟩, hconv⟩ := hclf
  set H := hypermapOfFan 0 V E hfan; set f := H.faceMap
  have hD_coe : (H.darts : Set (V3 × V3)) = dart1OfFan V E := by dsimp [H, hypermapOfFan]; exact
    (finite_dart1_fan hfan).coe_toFinset
  have hD_card : H.darts.card = 8 := by have hc := dart1_ncard_eq_two_mul_V hfan hdeg; rw [←
    Set.ncard_coe_finset H.darts, hD_coe, hc, hcard]
  have hFF_card : FF.ncard = 4 := by have h1 := hdih.1; omega
  have hord : HasOrders f 4 := by rw [← hFF_card]; exact hdih.2.2.1
  have hFF_sub_D : FF ⊆ (H.darts : Set (V3 × V3)) := fun y hy => by
    rw [hFFeq] at hy; obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using hx0D
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_contra hnot
      exact hnot (by rwa [f.injective (H.faceMap_permutes _ hnot)])
  have hd_in_dart1 : ∀ n : ℕ, (f ^ n) x0 ∈ dart1OfFan V E := fun n => by
    rw [← hD_coe]
    apply hFF_sub_D
    rw [hFFeq]
    exact ⟨n, rfl⟩
  have hf_on_dart1 : ∀ d ∈ dart1OfFan V E, f d = fFanPair 0 V E d := fun d hd => by
    dsimp [f, H, hypermapOfFan]
    exact apply_extendPerm_of_mem (by rwa [Set.Finite.coe_toFinset])
  have hf_fst : ∀ n : ℕ, ((f ^ (n + 1)) x0).1 = ((f ^ n) x0).2 := fun n => by
    rw [pow_succ', Equiv.Perm.mul_apply, hf_on_dart1 _ (hd_in_dart1 n)]
    rfl
  have hf_mod : ∀ n : ℕ, (f ^ n) x0 = (f ^ (n % 4)) x0 := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, Equiv.Perm.mul_apply, pow_mul, hord.2, one_pow,
      Equiv.Perm.one_apply]
  let d : Fin 4 → V3 × V3 := fun i => (f ^ i.val) x0; let v : Fin 4 → V3 := fun i => (d i).1
  have hd_eq : ∀ i : Fin 4, d i = (v i, v (i + 1)) := fun i => Prod.ext rfl (by
    change (d i).2 = ((f ^ (i + 1).val) x0).1
    rw [show (i + 1).val = (i.val + 1) % 4 by fin_cases i <;> decide, ← hf_mod (i.val + 1), hf_fst])
  have hd_mem_d1 : ∀ i : Fin 4, (v i, v (i + 1)) ∈ dart1OfFan V E := fun i => hd_eq i ▸ hd_in_dart1
    i.val
  have he_mem : ∀ i : Fin 4, {v i, v (i + 1)} ∈ E := fun i => hd_mem_d1 i
  have hFF_range : FF = Set.range d := by
    ext y; rw [hFFeq]
    exact ⟨fun ⟨n, hn⟩ => ⟨⟨n % 4, Nat.mod_lt n (by omega)⟩, hn ▸ (hf_mod n).symm⟩, fun ⟨i, hi⟩ =>
      ⟨i.val, hi⟩⟩
  have hV_sub : V ⊆ Set.range v := fun u hu => by
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdeg u hu]; omega)
    have hcov := hdih.2.1 x0 hx0D; rw [← hFFeq] at hcov
    rcases (hcov ▸ (hD_coe ▸ hw : (u, w) ∈ (H.darts : Set (V3 × V3)))) with hmem | ⟨y, hy, hyEq⟩
    · rw [hFF_range] at hmem; obtain ⟨i, hi⟩ := hmem; exact ⟨i, congrArg Prod.fst hi⟩
    · have hn : H.nodeMap y = nFanPair 0 V E y := by
        dsimp [H, hypermapOfFan]
        apply apply_extendPerm_of_mem
        rw [Set.Finite.coe_toFinset]
        exact hD_coe ▸ hFF_sub_D hy
      rw [hn] at hyEq; rw [hFF_range] at hy; obtain ⟨i, rfl⟩ := hy; exact ⟨i, (Prod.mk.inj hyEq).1⟩
  have hrange_sub : Set.range v ⊆ V := by rintro _ ⟨i, rfl⟩; exact (mem_dart1_endpoints hfan
    (hd_mem_d1 i)).1
  have hV_eq : V = Set.range v := Set.Subset.antisymm hV_sub hrange_sub
  have hv_inj : Function.Injective v := by
    have hcard_img : (Finset.univ.image v).card = (Finset.univ : Finset (Fin 4)).card := by
      have hset : (Finset.univ.image v : Set V3) = V := by rw [hV_eq]; ext x; simp
      rw [← Set.ncard_coe_finset, hset, hcard]; simp
    intro i j hij; exact Finset.card_image_iff.mp hcard_img (Finset.mem_univ i) (Finset.mem_univ j)
      hij
  have hee_eq : ∀ i : Fin 4, ee (v i) E = {v (i + 1), v (i + 3)} := fun i => by
    have hne13 : v (i + 1) ≠ v (i + 3) := fun h => absurd (hv_inj h) (by fin_cases i <;> decide)
    have hsub2 : ({v (i + 1), v (i + 3)} : Set V3) ⊆ ee (v i) E := fun z hz => by
      rcases hz with rfl | rfl
      · exact he_mem i
      · have h := he_mem (i + 3)
        rwa [show i + 3 + 1 = i by fin_cases i <;> decide, Set.pair_comm] at h
    have hfin : (ee (v i) E).Finite := hfan.2.2.1.1.subset (fun w (hw : w ∈ ee (v i) E) => hfan.1
      (Set.mem_sUnion.mpr ⟨{v i, w}, hw, by simp⟩))
    have hc1 : ({v (i + 1), v (i + 3)} : Set V3).ncard = 2 := Set.ncard_pair hne13
    have hc2 : (ee (v i) E).ncard = 2 := hdeg (v i) (hrange_sub ⟨i, rfl⟩)
    exact (Set.eq_of_subset_of_ncard_le hsub2 (by omega) hfin).symm
  have hnonE : ∀ i : Fin 4, {v i, v (i + 2)} ∉ E := fun i h => by
    have hmem : v (i + 2) ∈ ee (v i) E := h; rw [hee_eq i] at hmem
    rcases hmem with h1 | h3 <;> exact absurd (hv_inj ‹_›) (by fin_cases i <;> decide)
  have hA : ∀ i : Fin 4, azimInFan (d i) E = azim 0 (v i) (v (i + 1)) (v (i + 3)) ∧
      wedgeInFanGe (d i) E = wedgeGe 0 (v i) (v (i + 1)) (v (i + 3)) := fun i => by
    have hsig := sigmaFan_of_two hfan (fun h => absurd (hv_inj h) (by fin_cases i <;> decide))
      (hee_eq i)
    rw [hd_eq i]
    have hgt : 1 < (ee (v i) E).ncard := by rw [hdeg (v i) (hrange_sub ⟨i, rfl⟩)]; omega
    exact ⟨by unfold azimInFan; simp [hgt, hsig], by unfold wedgeInFanGe; simp [hgt, hsig]⟩
  have hconv_i : ∀ i : Fin 4, azim 0 (v i) (v (i + 1)) (v (i + 3)) ≤ Real.pi ∧
      v (i + 2) ∈ wedgeGe 0 (v i) (v (i + 1)) (v (i + 3)) := fun i => by
    have hc := hconv (d i) (by rw [hFF_range]; exact ⟨i, rfl⟩)
    rw [(hA i).1, (hA i).2] at hc; exact ⟨hc.1, hc.2 (hrange_sub ⟨i + 2, rfl⟩)⟩
  have hV4 : V = {v 0, v 1, v 2, v 3} := by
    rw [hV_eq]; ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
      Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff,
        eq_comm]; rfl
  have htau : tauFun V E FF = rho ‖v 0‖ * azim 0 (v 0) (v 1) (v 3) + rho ‖v 1‖ * azim 0 (v 1) (v 2)
    (v 0) +
      rho ‖v 2‖ * azim 0 (v 2) (v 3) (v 1) + rho ‖v 3‖ * azim 0 (v 3) (v 0) (v 2) - 2 * (Real.pi +
        sol0) := by
    unfold tauFun setSum; rw [hFF_card]
    have hfinFF : FF.Finite := by rw [hFF_range]; exact Set.finite_range d
    simp only [hfinFF, ↓reduceDIte, show hfinFF.toFinset = Finset.univ.image d by ext y; simp
      [hFF_range]]
    rw [Finset.sum_image (fun _ _ _ _ h => hv_inj (congrArg Prod.fst h)), Fin.sum_univ_four]
    have hs : ∀ i : Fin 4, rhoFun ‖(d i).1‖ * azimInFan (d i) E = rho ‖v i‖ * azim 0 (v i) (v (i +
      1)) (v (i + 3)) :=
      fun i => by change rhoFun ‖v i‖ * azimInFan (d i) E = _; rw [(hA i).1, rho_rho_fun]
    rw [hs 0, hs 1, hs 2, hs 3]; norm_num; ring
  have hfan6 := hfan.2.2.2.2.1
  have hne_fn : ∀ {i j : Fin 4}, i ≠ j → v i ≠ v j := fun hij h => hij (hv_inj h)
  refine ⟨v 0, v 1, v 2, v 3, hne_fn (by decide), hne_fn (by decide), hne_fn (by decide),
    hne_fn (by decide), hne_fn (by decide), hne_fn (by decide),
    hV4, ⟨he_mem 0, he_mem 1, he_mem 2, he_mem 3⟩, ⟨hnonE 0, hnonE 1⟩,
    ⟨hfan6 _ (he_mem 0), hfan6 _ (he_mem 1), hfan6 _ (he_mem 2), hfan6 _ (he_mem 3)⟩,
    hconv_i 0, hconv_i 1, hconv_i 2, hconv_i 3, htau⟩

/-! ## 6. Exact 2-Triangle Diagonal Splits & 4-Triangle Lagrange Telescoping Identity -/

private theorem quad_dih_split {a b c d : V3} (ha : a ≠ 0)
    (hab : ¬ Collinear3 0 a b) (hac : ¬ Collinear3 0 a c) (had : ¬ Collinear3 0 a d)
    (hle : azim 0 a b d ≤ Real.pi) (hw : c ∈ wedgeGe 0 a b d) :
    azim 0 a b d = dihV 0 a b d ∧ dihV 0 a b d = dihV 0 a b c + dihV 0 a c d :=
  ⟨azim_eq_dihV_of_le_pi hab had hle, by
    have := azim_add_of_le ha hab hac had hw.2; have := azim_eq_dihV_of_le_pi hab had hle
    have := azim_eq_dihV_of_le_pi hab hac (le_trans hw.2 hle)
    have := azim_eq_dihV_of_le_pi hac had (by linarith [azim_nonneg 0 a b c]); linarith⟩

theorem quad_splits_and_lagrange {v0 v1 v2 v3 : V3}
    (hv0 : v0 ≠ 0) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0)
    (h01 : ¬ Collinear3 0 v0 v1) (h12 : ¬ Collinear3 0 v1 v2) (h23 : ¬ Collinear3 0 v2 v3)
    (h30 : ¬ Collinear3 0 v3 v0) (h02 : ¬ Collinear3 0 v0 v2) (h13 : ¬ Collinear3 0 v1 v3)
    (hc0 : azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3) (hc1 : azim 0 v1 v2 v0 ≤ Real.pi ∧
      v3 ∈ wedgeGe 0 v1 v2 v0)
    (hc2 : azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1) (hc3 : azim 0 v3 v0 v2 ≤ Real.pi ∧
      v1 ∈ wedgeGe 0 v3 v0 v2) :
    let T := rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
             rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0)
    (T = tau3 v1 v2 v0 + tau3 v3 v0 v2) ∧ (T = tau3 v2 v3 v1 + tau3 v0 v1 v3) ∧
    (∀ cDih r1 : ℝ, let F (a b c : V3) : ℝ := (1 / 2) * tau3 a b c +
        cDih * (dihV 0 a b c - dihV 0 b c a - dihV 0 c a b) + r1 * (2 * ‖a‖ - ‖b‖ - ‖c‖)
      T = F v1 v2 v0 + F v3 v0 v2 + F v2 v3 v1 + F v0 v1 v3) := by
  have hsw : ∀ {x y : V3}, ¬ Collinear3 0 x y → ¬ Collinear3 0 y x := fun h h' => h (by simpa
    [Collinear3, Set.pair_comm] using h')
  obtain ⟨ha0_d, hd0⟩ := quad_dih_split hv0 h01 h02 (hsw h30) hc0.1 hc0.2
  obtain ⟨ha1_d, hd1⟩ := quad_dih_split hv1 h12 h13 (hsw h01) hc1.1 hc1.2
  obtain ⟨ha2_d, hd2⟩ := quad_dih_split hv2 h23 (hsw h02) (hsw h12) hc2.1 hc2.2
  obtain ⟨ha3_d, hd3⟩ := quad_dih_split hv3 h30 (hsw h13) (hsw h23) hc3.1 hc3.2
  have hs02 : rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) = tau3 v1 v2 v0
        + tau3 v3 v0 v2 := by
    unfold tau3; rw [ha0_d, ha1_d, ha2_d, ha3_d, hd0, hd2]; ring
  have hs13 : rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) = tau3 v2 v3 v1
        + tau3 v0 v1 v3 := by
    unfold tau3; rw [ha0_d, ha1_d, ha2_d, ha3_d, hd1, hd3]; ring
  exact ⟨hs02, hs13, fun cDih r1 => by dsimp only; linear_combination (1 / 2) * hs02 + (1 / 2) *
    hs13 - cDih * hd0 - cDih * hd1 - cDih * hd2 - cDih * hd3⟩

end Kepler.Text.Local.QuadDirect
