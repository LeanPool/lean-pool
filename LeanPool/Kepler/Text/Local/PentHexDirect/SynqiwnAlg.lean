/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Trig.SphereKit
public import LeanPool.Kepler.Text.Local.PentHexDirect.PtolemyVpw

/-!
# Synqiwn Alg

Kepler.Text.Local.PentHexDirect.SynqiwnAlg

  Pure algebraic lemmas for the `Fin 5 → V3` variational engine:
  1. `SYNQIWN` (`deltaX4 < 0` when `d ≥ 3.01` and any two of `{y2, y3, y5, y6}` equal `2`),
     implying `π / 2 < dihY` (`> 90°`).
  2. Non-collinearity with origin (`upsX > 0`) for 1-edge and 2-edge chains.
  3. Strict positivity `0 < dihY` when opposite diagonal `≥ 3.01`, plus `5T1` ear `deltaY ≥ 20`.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text

namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Elementary `atn2` & Algebraic `SYNQIWN` (`deltaX4 < 0` ⟹ `π/2 < dihY`) -/

private lemma atn2_eq_arctan {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  unfold atn2
  split_ifs with h1 h2 h3
  · rfl
  · have := Real.arctan_inv_of_pos (div_pos h2 hx)
    rw [inv_div] at this; linarith
  · have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h3 hx)
    rw [inv_div] at this; linarith
  · exfalso; exact h1 (by simpa [le_antisymm (not_lt.mp h2) (not_lt.mp h3)] using hx)

private lemma sq_box {y lo hi : ℝ} (h1 : lo ≤ y) (h2 : y ≤ hi) (hlo : 0 ≤ lo) :
    lo * lo ≤ y * y ∧ y * y ≤ hi * hi :=
  ⟨by nlinarith, by nlinarith⟩

/-- Exact `atn2` positivity: when `0 ≤ x` and `0 < y`, `0 < atn2 x y`. -/
lemma atn2_pos_of_y_pos {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 < y) : 0 < atn2 x y := by
  unfold atn2
  split_ifs with h1
  · exact Real.arctan_pos.mpr (div_pos hy (lt_of_le_of_lt (abs_nonneg y) h1))
  · linarith [Real.arctan_lt_pi_div_two (x / y), Real.pi_pos]

/-- Exact `atn2` lower bound: whenever `0 < x`, `-π / 2 < atn2 x y`. -/
lemma neg_pi_div_two_lt_atn2 {x y : ℝ} (hx : 0 < x) : -(Real.pi / 2) < atn2 x y := by
  rw [atn2_eq_arctan hx]; exact Real.neg_pi_div_two_lt_arctan _

/-- Whenever `deltaX4 < 0`, we have `π / 2 < dihY`. -/
theorem dihY_gt_pi_div_two_of_deltaX4_neg {y1 y2 y3 y4 y5 y6 : ℝ}
    (hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0) :
    Real.pi / 2 < dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf
  linarith [atn2_pos_of_y_pos (Real.sqrt_nonneg (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 *
    y3) (y4 * y4) (y5 * y5) (y6 * y6))) (neg_pos.mpr hd4)]

/-- `deltaX4` symmetry under swapping `(x2, x6) ↔ (x3, x5)`. -/
lemma deltaX4_sym (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x3 x2 x4 x6 x5 = deltaX4 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX4; ring

/-- Key polynomial identity: `4 * x1 * deltaX + deltaX4^2 = upsX(x1,x2,x6) * upsX(x1,x3,x5)`. -/
lemma four_x1_deltaX_add_deltaX4_sq (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by
  unfold deltaX deltaX4 upsX; ring

/-- **SYNQIWN Case A (Prolonged edge)**: `y2 = 2 ∧ y3 = 2`, `y4 ≥ 3.01`, `y5 ∈ [2, 3.01]`,
`y6 ∈ [2, 2.52]` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y3_eq2_pro {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2
  : y2 = 2) (hy3 : y3 = 2)
    (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 3.01) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy2; subst hy3; unfold deltaX4
  set x1 := y1 * y1; set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  obtain ⟨hx1a, hx1b⟩ := sq_box hy1 hy1' (by norm_num)
  obtain ⟨hx5a, hx5b⟩ := sq_box hy5 hy5' (by norm_num)
  obtain ⟨hx6a, hx6b⟩ := sq_box hy6 hy6' (by norm_num)
  have hx4 : (9.0601 : ℝ) ≤ x4 := by nlinarith only [hy4]
  have ha : (4 + x1 - x6) * (9.0601 - x5) ≥ 0 := mul_nonneg (by linarith only [hx1a, hx6b]) (by
    linarith only [hx5b])
  by_cases hx1c : x1 ≤ 5.0601
  · have hb : (4 + x1 - 9.0601) * (x6 - 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only
    [hx1c]) (by linarith only [hx6a])
    nlinarith only [hx1a, hx1c, hx4, hx5a, hx5b, hx6a, hx6b, ha, hb]
  · have hb : (4 + x1 - 9.0601) * (6.3504 - x6) ≥ 0 := mul_nonneg (by linarith only [hx1c]) (by
    linarith only [hx6b])
    nlinarith only [hx1c, hx1b, hx4, hx5a, hx5b, hx6a, hx6b, ha, hb]

/-- Symmetric prolonged-edge Case A (`y5 ∈ [2, 2.52], y6 ∈ [2, 3.01]`). -/
theorem deltaX4_neg_of_y2_y3_eq2_pro_sym {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
  (hy2 : y2 = 2) (hy3 : y3 = 2)
    (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 3.01) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  rw [← deltaX4_sym]; exact deltaX4_neg_of_y2_y3_eq2_pro hy1 hy1' hy3 hy2 hy4 hy6 hy6' hy5 hy5'

/-- **SYNQIWN Case A**: `y2 = 2 ∧ y3 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y3_eq2 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : y2
  = 2) (hy3 : y3 = 2)
    (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 :=
  deltaX4_neg_of_y2_y3_eq2_pro hy1 hy1' hy2 hy3 hy4 hy5 (by linarith) hy6 hy6'

/-- **SYNQIWN Case B**: `y2 = 2 ∧ y5 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y5_eq2 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : y2
  = 2)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52) (hy4 : 3.01 ≤ y4) (hy5 : y5 = 2) (hy6 : 2 ≤ y6) (hy6' : y6 ≤
      2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy2; subst hy5; unfold deltaX4
  set x1 := y1 * y1; set x3 := y3 * y3; set x4 := y4 * y4; set x6 := y6 * y6
  obtain ⟨hx1a, hx1b⟩ := sq_box hy1 hy1' (by norm_num)
  obtain ⟨hx3a, hx3b⟩ := sq_box hy3 hy3' (by norm_num)
  obtain ⟨hx6a, hx6b⟩ := sq_box hy6 hy6' (by norm_num)
  have hx4 : (9.0601 : ℝ) ≤ x4 := by nlinarith only [hy4]
  have h1 : (x1 + x6 - 4) * (6.3504 - x3) ≥ 0 := mul_nonneg (by linarith only [hx1a, hx6a]) (by
    linarith only [hx3b])
  have h2 : (x1 + 6.3504 - 4) * (6.3504 - x6) ≥ 0 := mul_nonneg (by linarith only [hx1a]) (by
    linarith only [hx6b])
  have h3 : (x1 - 4) * (x1 + 1.4194) ≥ 0 := mul_nonneg (by linarith only [hx1a]) (by linarith only
    [hx1a])
  nlinarith only [hx1a, hx1b, hx3a, hx3b, hx4, hx6a, hx6b, h1, h2, h3]

/-- **SYNQIWN Case C**: `y3 = 2 ∧ y6 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y3_y6_eq2 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : 2
  ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : y3 = 2) (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52) (hy6 : y6 = 2) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  rw [← deltaX4_sym]; exact deltaX4_neg_of_y2_y5_eq2 hy1 hy1' hy3 hy2 hy2' hy4 hy6 hy5 hy5'

/-- **SYNQIWN Case D**: `y3 = 2 ∧ y5 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y3_y5_eq2 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : 2
  ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : y3 = 2) (hy4 : 3.01 ≤ y4) (hy5 : y5 = 2) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy3; subst hy5; unfold deltaX4
  obtain ⟨hx1a, hx1b⟩ := sq_box hy1 hy1' (by norm_num)
  obtain ⟨hx2a, hx2b⟩ := sq_box hy2 hy2' (by norm_num)
  obtain ⟨hx6a, hx6b⟩ := sq_box hy6 hy6' (by norm_num)
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 := by nlinarith only [hy4]
  nlinarith only [hx1a, hx1b, hx2a, hx2b, hx4, hx6a, hx6b]

/-- **SYNQIWN Case E**: `y2 = 2 ∧ y6 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y6_eq2 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : y2
  = 2)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52) (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52) (hy6 : y6
      = 2) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  rw [← deltaX4_sym]; exact deltaX4_neg_of_y3_y5_eq2 hy1 hy1' hy3 hy3' hy2 hy4 hy6 hy5 hy5'

/-- **SYNQIWN Case F**: `y5 = 2 ∧ y6 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y5_y6_eq2 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : 2
  ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52) (hy4 : 3.01 ≤ y4) (hy5 : y5 = 2) (hy6 : y6 = 2) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy5; subst hy6; unfold deltaX4
  obtain ⟨hx1a, hx1b⟩ := sq_box hy1 hy1' (by norm_num)
  obtain ⟨hx2a, hx2b⟩ := sq_box hy2 hy2' (by norm_num)
  obtain ⟨hx3a, hx3b⟩ := sq_box hy3 hy3' (by norm_num)
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 := by nlinarith only [hy4]
  have h23 : -(y2 * y2 - 4) * (y3 * y3 - 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only
    [hx2a]) (by linarith only [hx3a])
  nlinarith only [hx1a, hx1b, hx2a, hx2b, hx3a, hx3b, hx4, h23]

/-! ## 2. Non-Collinearity with Origin (`upsX > 0`) for 1-edge and 2-edge chains -/

/-- Dot product identity in `V3`: `2 * (u ⬝ᵥ v) = ‖u‖^2 + ‖v‖^2 - dist u v ^ 2`. -/
lemma two_dot_eq_norm_sq_sub_dist_sq (u v : V3) :
    2 * ((u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) = ‖u‖ ^ 2 + ‖v‖ ^ 2 - dist u v ^ 2 := by
  rw [norm_sq_v3, norm_sq_v3, dist_sq_v3]
  simp only [dotProduct, Fin.sum_univ_three]; ring

/-- `upsX (‖u‖^2) (‖v‖^2) (dist u v ^ 2) = 4 * (‖u‖^2 * ‖v‖^2 - (u ⬝ᵥ v)^2)`. -/
lemma upsX_eq_four_gram (u v : V3) :
    upsX (‖u‖ ^ 2) (‖v‖ ^ 2) (dist u v ^ 2) =
      4 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ((u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) ^ 2) := by
  have hd := two_dot_eq_norm_sq_sub_dist_sq u v
  unfold upsX; nlinarith only [hd]

/-- Any edge in `[2, 2.52]` with norms `≥ 2` has strictly positive dot product `≥ 0.82`. -/
lemma dot_pos_of_edge {u v : V3}
    (hu : 2 ≤ ‖u‖) (hv : 2 ≤ ‖v‖) (he : dist u v ≤ 2.52) :
    0.82 ≤ (u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
  have hd := two_dot_eq_norm_sq_sub_dist_sq u v
  have h1 : (4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith only [hu]
  have h2 : (4 : ℝ) ≤ ‖v‖ ^ 2 := by nlinarith only [hv]
  have h3 : dist u v ^ 2 ≤ 6.3504 := by nlinarith only [he, dist_nonneg (x := u) (y := v)]
  linarith only [hd, h1, h2, h3]

/-- `u` and `w` connected by a 2-edge chain `(u, v, w)` (edges `≤ 2.52`, norms `∈ [2, 2.52]`,
`2 ≤ dist u w`) are NEVER collinear with `0` (`upsX > 0`)! -/
theorem upsX_pos_of_two_step {u v w : V3} (hu : 2 ≤ ‖u‖) (hu' : ‖u‖ ≤ 2.52) (hv : 2 ≤ ‖v‖) (_hv' :
  ‖v‖ ≤ 2.52)
    (hw : 2 ≤ ‖w‖) (hw' : ‖w‖ ≤ 2.52) (huv : dist u v ≤ 2.52) (hvw : dist v w ≤ 2.52) (huw : 2 ≤
      dist u w) :
    0 < upsX (‖u‖ ^ 2) (‖w‖ ^ 2) (dist u w ^ 2) := by
  rw [upsX_eq_four_gram]; set uw : ℝ := (u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)
  have hdot : uw = u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 + u.ofLp 2 * w.ofLp 2 := by simp [uw,
    dotProduct, Fin.sum_univ_three]
  have hsu := norm_sq_v3 u; have hsw := norm_sq_v3 w
  have hcs : uw ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
    nlinarith only [show ‖u‖ ^ 2 * ‖w‖ ^ 2 - uw ^ 2 = (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) ^
      2 + (u.ofLp 0 * w.ofLp 2 - u.ofLp 2 * w.ofLp 0) ^ 2 +
        (u.ofLp 1 * w.ofLp 2 - u.ofLp 2 * w.ofLp 1) ^ 2 by rw [hsu, hsw, hdot]; ring,
      sq_nonneg (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0), sq_nonneg (u.ofLp 0 * w.ofLp 2 - u.ofLp
        2 * w.ofLp 0), sq_nonneg (u.ofLp 1 * w.ofLp 2 - u.ofLp 2 * w.ofLp 1)]
  rcases lt_or_eq_of_le hcs with hlt | heq
  · linarith only [hlt]
  · exfalso
    rcases mul_eq_zero.mp (show (uw - ‖u‖ * ‖w‖) * (uw + ‖u‖ * ‖w‖) = 0 by
        rw [show (uw - ‖u‖ * ‖w‖) * (uw + ‖u‖ * ‖w‖) = uw ^ 2 - ‖u‖ ^ 2 * ‖w‖ ^ 2 by ring, heq,
          sub_self]) with h | h
    · have hd := two_dot_eq_norm_sq_sub_dist_sq u w; change 2 * uw = _ at hd
      nlinarith only [hd, h, hu, hu', hw, hw', huw]
    · have hsum0 : ‖‖w‖ • u + ‖u‖ • w‖ ^ 2 = 0 := by
        have hr : 2 * ‖u‖ * ‖w‖ * uw + 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) = 0 := by
          rw [show uw = -(‖u‖ * ‖w‖) by linarith]
          ring
        rw [norm_sq_v3]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -(‖w‖ ^ 2 * hsu) - ‖u‖ ^ 2 * hsw - 2 * ‖u‖ * ‖w‖ * hdot + hr
      have hdotv : ((‖w‖ • u + ‖u‖ • w : V3) : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) = 0 := by
        rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0)]
        simp
      have hdot_exp : ((‖w‖ • u + ‖u‖ • w : V3) : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) =
          ‖w‖ * ((u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) + ‖u‖ * ((w : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) :=
            by
        simp only [dotProduct, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
          ring
      have huv_pos := dot_pos_of_edge hu hv huv; have hvw_pos : 0.82 ≤ (w : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3
        → ℝ) := by simpa [dotProduct_comm] using dot_pos_of_edge hv hw hvw
      nlinarith only [hdotv, hdot_exp, huv_pos, hvw_pos, hu, hw]

/-- Non-collinearity for a 1-edge pair `(u, w)` with `2 ≤ dist u w ≤ 2.52`. -/
theorem upsX_pos_of_edge {u w : V3} (hu : 2 ≤ ‖u‖) (hu' : ‖u‖ ≤ 2.52) (hw : 2 ≤ ‖w‖) (hw' : ‖w‖ ≤
  2.52)
    (he_lo : 2 ≤ dist u w) (he_hi : dist u w ≤ 2.52) : 0 < upsX (‖u‖ ^ 2) (‖w‖ ^ 2) (dist u w ^ 2)
      := by
  rw [upsX_eq_four_gram]; have hd := two_dot_eq_norm_sq_sub_dist_sq u w; have hpos :=
    dot_pos_of_edge hu hw he_hi
  have hlt : (u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ) < ‖u‖ * ‖w‖ := by
    have h1 : (‖u‖ - ‖w‖) ^ 2 ≤ (0.52 : ℝ) ^ 2 := by nlinarith only [hu, hu', hw, hw']
    have h2 : (4 : ℝ) ≤ dist u w ^ 2 := by nlinarith only [he_lo]
    nlinarith only [hd, h1, h2]
  nlinarith only [hlt, hpos, hu, hw]

/-! ## 3. Strict positivity of `dihY` when `y4 ≥ 3.01` -/

/-- Upper bound `deltaX4 ≤ 14` on `y1,y2,y3,y5,y6 ∈ [2, 2.52]`, `y4 ≥ 3.01`. -/
lemma deltaX4_le_14_of_diag_ge_301 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 :
  2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52) (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52) (hy6 : 2 ≤
      y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤ 14 := by
  unfold deltaX4; set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6
    := y6 * y6
  obtain ⟨hx1a, hx1b⟩ := sq_box hy1 hy1' (by norm_num)
  obtain ⟨hx2a, hx2b⟩ := sq_box hy2 hy2' (by norm_num)
  obtain ⟨hx3a, hx3b⟩ := sq_box hy3 hy3' (by norm_num)
  obtain ⟨hx5a, hx5b⟩ := sq_box hy5 hy5' (by norm_num)
  obtain ⟨hx6a, hx6b⟩ := sq_box hy6 hy6' (by norm_num)
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 := by nlinarith only [hy4]
  have h1 : (x1 + x2 - x6) * (6.3504 - x5) ≥ 0 := mul_nonneg (by linarith only [hx1a, hx2a, hx6b])
    (by linarith only [hx5b])
  have h2 : (x1 + x3 - 6.3504) * (6.3504 - x6) ≥ 0 := mul_nonneg (by linarith only [hx1a, hx3a]) (by
    linarith only [hx6b])
  have h3 : (x1 + 6.3504 - x3) * (6.3504 - x2) ≥ 0 := mul_nonneg (by linarith only [hx1a, hx3b]) (by
    linarith only [hx2b])
  have h4 : x1 * (6.3504 - x3) ≥ 0 := mul_nonneg (by linarith only [hx1a]) (by linarith only [hx3b])
  nlinarith only [hx1a, hx1b, hx2a, hx2b, hx3a, hx3b, hx4, hx5a, hx5b, hx6a, hx6b, h1, h2, h3, h4]

/-- Lower bound `48 ≤ upsX` on `y1, y2, y6 ∈ [2, 2.52]` (sharp at regular `[2,2,2]`). -/
lemma upsX_ge_48_of_box {y1 y2 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2' : y2 ≤
  2.52) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    48 ≤ upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  unfold upsX; obtain ⟨hx1a, _⟩ := sq_box hy1 hy1' (by norm_num); obtain ⟨hx2a, _⟩ := sq_box hy2
    hy2' (by norm_num); obtain ⟨hx6a, _⟩ := sq_box hy6 hy6' (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx1a) (sub_nonneg.mpr hx2a), mul_nonneg (sub_nonneg.mpr
    hx1a) (sub_nonneg.mpr hx6a), mul_nonneg (sub_nonneg.mpr hx2a) (sub_nonneg.mpr hx6a)]

/-- **Strict positivity of `dihY`**: whenever `y1,y2,y3,y5,y6 ∈ [2, 2.52]` and `y4 ≥ 3.01`
(with `0 ≤ deltaY`), we strictly have `0 < dihY y1 y2 y3 y4 y5 y6`. -/
theorem dihY_pos_of_diag_ge_301 {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52) (hy2 : 2 ≤
  y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52) (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52) (hy6 : 2 ≤
      y6) (hy6' : y6 ≤ 2.52) :
    0 < dihY y1 y2 y3 y4 y5 y6 := by
  by_cases hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0
  · linarith [dihY_gt_pi_div_two_of_deltaX4_neg hd4, Real.pi_pos]
  · have hd4_le := deltaX4_le_14_of_diag_ge_301 hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6 hy6'
    have hu1 := upsX_ge_48_of_box hy1 hy1' hy2 hy2' hy6 hy6'; have hu2 := upsX_ge_48_of_box hy1 hy1'
      hy3 hy3' hy5 hy5'
    have hid := four_x1_deltaX_add_deltaX4_sq (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6
      * y6)
    have h4xd_pos : 0 < 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6
      * y6) := by
      have hprod : (2304 : ℝ) ≤ upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 *
        y5) := by
        nlinarith only [hu1, hu2]
      have hd4_sq : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ^ 2 ≤ 196 :=
        by
        nlinarith only [hd4_le, le_of_not_gt hd4]
      linarith only [hid, hprod, hd4_sq]
    unfold dihY dihXf; linarith [neg_pi_div_two_lt_atn2 (y := -(deltaX4 (y1 * y1) (y2 * y2) (y3 *
      y3) (y4 * y4) (y5 * y5) (y6 * y6))) (Real.sqrt_pos.mpr h4xd_pos)]

/-! ## 4. Extensions for `Poly5M2` & `5T1` `deltaY ≥ 20` -/

/-- `upsX > 0` for a triangle with two norms `∈ [2, 2.52]` and one edge `∈ [2, 3.01]`. -/
lemma upsX_pos_of_edge_301 {a b c : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
  (hc1 : 2 ≤ c) (hc2 : c ≤ 3.01) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [show upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) by
    unfold upsX; ring]
  have : 0 < a + b + c := by linarith
  have : 0 < a + b - c := by linarith
  have : 0 < a - b + c := by linarith
  have : 0 < -a + b + c := by linarith
  positivity

private lemma nonneg_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h0 : g 0 = 0) (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (hnn : ∀ t : ℝ, 0 ≤ g' t) : 0 ≤ g x := by
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t _ => by
      rw [(hd t).deriv]
      exact hnn t)
  linarith [hmono Set.self_mem_Ici hx hx]

/-- Exact polynomial lower bound `x - x^3/3 + x^5/5 - x^7/7 ≤ arctan x` for `0 ≤ x`. -/
lemma arctan_ge_poly7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x
  := by
  have h := nonneg_of_hasDerivAt_nonneg (g := fun t => Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 -
    t ^ 7 / 7))
    (g' := fun t => t ^ 8 / (1 + t ^ 2)) hx (by simp) (fun t => by
      have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7) (1 - t ^ 2 + t ^ 4 -
        t ^ 6) t :=
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add ((hasDerivAt_pow 5
          t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)).congr_deriv (by ring)
      refine ((Real.hasDerivAt_arctan t).sub hp).congr_deriv ?_
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; ring) (fun t => by positivity)
  linarith

private lemma dihY_ratio_step {y1 y2 y3 y4 y5 y6 r sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (_hr : 0 <
  r) (hy1 : 0 < y1)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6) (hsd : 0 < sgn * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 *
      y4) (y5 * y5) (y6 * y6))
    (hsq : r ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤ (deltaX4 (y1 * y1) (y2 * y2) (y3 *
      y3) (y4 * y4) (y5 * y5) (y6 * y6)) ^ 2) :
    Real.arctan r ≤ (-sgn) * (dihY y1 y2 y3 y4 y5 y6 - Real.pi / 2) := by
  set S := Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6); set d4 := deltaX4 (y1 * y1) (y2 *
    y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have hspos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hrat : r ≤ (sgn * d4) / S := by
    rw [le_div_iff₀ hspos]
    have hss : (r * S) ^ 2 ≤ (sgn * d4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      rcases hsgn with rfl | rfl <;> simpa using hsq
    nlinarith only [hss, hsd, _hr, hspos]
  have hd_eq : dihY y1 y2 y3 y4 y5 y6 - Real.pi / 2 = Real.arctan (-d4 / S) := by
    unfold dihY dihXf
    rw [show √(4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
      S from rfl,
      atn2_eq_arctan hspos]
    dsimp only [d4, S]; ring
  rw [hd_eq]
  rcases hsgn with rfl | rfl
  · rw [one_mul] at hrat; have harc := Real.arctan_le_arctan_iff.mpr hrat; rw [show -d4 / S = -(d4 /
    S) by ring, Real.arctan_neg]; linarith
  · rw [neg_one_mul] at hrat; have harc := Real.arctan_le_arctan_iff.mpr hrat; linarith

/-- Lower bound on `dihY` from a positive lower bound `r` on `-deltaX4 / sqrt(4 * x1 * deltaX)`. -/
lemma dihY_ge_pi_div_two_add_arctan_of_ratio {y1 y2 y3 y4 y5 y6 r : ℝ} (hy1 : 0 < y1) (_hr : 0 < r)
  (hΔ : 0 ≤ deltaY y1 y2 y3 y4 y5 y6)
    (hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0)
    (hsq : r ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤ (deltaX4 (y1 * y1) (y2 * y2) (y3 *
      y3) (y4 * y4) (y5 * y5) (y6 * y6)) ^ 2) :
    Real.pi / 2 + Real.arctan r ≤ dihY y1 y2 y3 y4 y5 y6 := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · unfold dihY dihXf; rw [show deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
    0 from hΔ0.symm, mul_zero, Real.sqrt_zero]; unfold atn2
    split_ifs with h1 h2 h3
    · linarith [abs_nonneg (-deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))]
    · rw [zero_div, Real.arctan_zero, sub_zero]; linarith [Real.arctan_lt_pi_div_two r]
    · linarith [hd4]
    · linarith [hd4]
  · linarith [dihY_ratio_step (Or.inr rfl) _hr hy1 hΔpos (by linarith) hsq]

/-- Upper bound on `dihY` from a positive lower bound `r` on `deltaX4 / sqrt(4 * x1 * deltaX)`. -/
lemma dihY_le_pi_div_two_sub_arctan_of_ratio {y1 y2 y3 y4 y5 y6 r : ℝ} (hy1 : 0 < y1) (_hr : 0 < r)
  (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd4 : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hsq : r ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤ (deltaX4 (y1 * y1) (y2 * y2) (y3 *
      y3) (y4 * y4) (y5 * y5) (y6 * y6)) ^ 2) :
    dihY y1 y2 y3 y4 y5 y6 ≤ Real.pi / 2 - Real.arctan r := by
  linarith [dihY_ratio_step (Or.inl rfl) _hr hy1 hΔ (by linarith) hsq]

private lemma arctan_03335_lt_0322 : Real.arctan 0.3335 < 0.322 := by
  have h := nonneg_of_hasDerivAt_nonneg (g := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t)
    (g' := fun t => t ^ 6 / (1 + t ^ 2))
    (by norm_num : (0 : ℝ) ≤ 0.3335) (by simp) (fun t => by
      have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 5) (1 - t ^ 2 + t ^ 4) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add ((hasDerivAt_pow 5
          t).div_const 5)).congr_deriv (by ring)
      refine (hp.sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; ring) (fun t => by positivity)
  norm_num at h; linarith

private lemma upsX_mono_slot2 {y1 y2 a b : ℝ} (ha : 0 ≤ b - a) (hsum : 0 ≤ 2 * (y1 * y1 + y2 * y2) -
  (b + a)) :
    upsX (y1 * y1) a (y2 * y2) ≤ upsX (y1 * y1) b (y2 * y2) := by
  have hid : upsX (y1 * y1) b (y2 * y2) - upsX (y1 * y1) a (y2 * y2) = (b - a) * (2 * (y1 * y1 + y2
    * y2) - (b + a)) := by unfold upsX; ring
  nlinarith

/-- Pure algebraic `5T1` ear volume bound: for an ear `(y0, y1, y2, d, 2, 2)` with
`y0 ∈ [2.25, 2.52]`, `y1, y2 ∈ [2, 2.32]`, `d ∈ [3.01, 3.237]`, `0 ≤ deltaY`,
if `0.322 ≤ dihY y1 y0 y2 2 d 2` (the dihedral angle at vertex `v_0`), then `20 ≤ deltaY`. -/
theorem deltaY_ge_20_of_dih2_ge_0322 {y0 y1 y2 d : ℝ} (hy0 : 2.25 ≤ y0) (hy0' : y0 ≤ 2.52)
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.32) (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.32) (hd1 : 3.01 ≤ d) (hd2 : d ≤
      3.237)
    (hΔ : 0 ≤ deltaY y0 y1 y2 d 2 2) (hdih : 0.322 ≤ dihY y1 y0 y2 2 d 2) : 20 ≤ deltaY y0 y1 y2 d 2
      2 := by
  have hΔeq : deltaY y1 y0 y2 2 d 2 = deltaY y0 y1 y2 d 2 2 := by unfold deltaY deltaX; ring
  have hΔ' : 0 ≤ deltaY y1 y0 y2 2 d 2 := hΔeq ▸ hΔ
  obtain ⟨hx1a, hx1b⟩ := sq_box hy1 hy1' (by norm_num)
  obtain ⟨hx0a, hx0b⟩ := sq_box hy0 hy0' (by norm_num)
  obtain ⟨hx2a, hx2b⟩ := sq_box hy2 hy2' (by norm_num)
  obtain ⟨hxda, hxdb⟩ := sq_box hd1 hd2 (by norm_num)
  have hlin : 4 * (y1 - 2) ≤ y1 * y1 - 4 := by nlinarith only [hy1]
  have hq : 0 ≤ (y1 * y1 - 4) * (5.3824 - y1 * y1) := mul_nonneg (by linarith only [hx1a]) (by
    linarith only [hx1b])
  have hu1 : 55.37 + 30 * (y1 - 2) ≤ upsX (y1 * y1) (y0 * y0) (2 * 2) :=
    le_trans (by unfold upsX; nlinarith only [hlin, hq, hy1, hx1a, hx1b])
      (upsX_mono_slot2 (y1 := y1) (y2 := 2) (a := 2.25 * 2.25) (b := y0 * y0) (by linarith only
        [hx0a]) (by linarith only [hx1a, hx0a, hx0b]))
  have hu2 : 57.858 + 70 * (y1 - 2) ≤ upsX (y1 * y1) (y2 * y2) (d * d) := by
    have hs := upsX_mono_slot2 (y1 := y1) (y2 := d) (a := 2 * 2) (b := y2 * y2) (by linarith only
      [hx2a]) (by linarith only [hx1a, hxda, hx2a, hx2b])
    have hid : (3.237 ^ 2 - 3.01 ^ 2) * upsX (y1 * y1) (2 * 2) (d * d) =
        (3.237 ^ 2 - d * d) * upsX (y1 * y1) (2 * 2) (3.01 * 3.01) + (d * d - 3.01 ^ 2) * upsX (y1 *
          y1) (2 * 2) (3.237 * 3.237) +
        (3.237 ^ 2 - 3.01 ^ 2) * (3.237 ^ 2 - d * d) * (d * d - 3.01 ^ 2) := by unfold upsX; ring
    have he1 : 57.858 + 70 * (y1 - 2) ≤ upsX (y1 * y1) (2 * 2) (3.01 * 3.01) := by
      unfold upsX
      nlinarith only [hlin, hq, hy1, hx1a, hx1b]
    have he2 : 57.858 + 70 * (y1 - 2) ≤ upsX (y1 * y1) (2 * 2) (3.237 * 3.237) := by
      unfold upsX
      nlinarith only [hlin, hq, hy1, hx1a, hx1b]
    have hpos_p : 0 ≤ (3.237 ^ 2 - 3.01 ^ 2) * (3.237 ^ 2 - d * d) * (d * d - 3.01 ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hxdb])) (by linarith only [hxda])
    have hlow : (3.237 ^ 2 - 3.01 ^ 2) * (57.858 + 70 * (y1 - 2)) ≤ (3.237 ^ 2 - 3.01 ^ 2) * upsX
      (y1 * y1) (2 * 2) (d * d) := by
      have h1 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 3.237 ^ 2 - d * d by linarith only [hxdb])
      have h2 := mul_le_mul_of_nonneg_left he2 (show 0 ≤ d * d - 3.01 ^ 2 by linarith only [hxda])
      linarith [hid, hpos_p, show (3.237 ^ 2 - d * d) * (57.858 + 70 * (y1 - 2)) + (d * d - 3.01 ^
        2) * (57.858 + 70 * (y1 - 2)) = (3.237 ^ 2 - 3.01 ^ 2) * (57.858 + 70 * (y1 - 2)) by ring]
    linarith [mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 3.237 ^ 2 - 3.01 ^ 2 by norm_num)]
  have hd4_pos : 0 < deltaX4 (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2) := by
    unfold deltaX4
    have ha := mul_nonneg (show 0 ≤ y1 * y1 + y2 * y2 - 4 by linarith only [hx1a, hx2a]) (show 0 ≤ d
      * d - 9.0601 by linarith only [hxda])
    have hb := mul_nonneg (show 0 ≤ y1 * y1 + 9.0601 - y0 * y0 by linarith only [hx1a, hx0b]) (show
      0 ≤ y2 * y2 - 4 by linarith only [hx2a])
    nlinarith only [hx1a, hx1b, hx0a, hx0b, hx2a, hx2b, hxda, hxdb, ha, hb]
  have hΔpos : 0 < deltaY y1 y0 y2 2 d 2 := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) hΔ'
    have hdih0 : dihY y1 y0 y2 2 d 2 = 0 := by
      unfold dihY dihXf; rw [show deltaX (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2) = 0
        from h0, mul_zero, Real.sqrt_zero]; unfold atn2
      split_ifs with h1 h2 h3
      · linarith [abs_nonneg (-deltaX4 (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2))]
      · linarith [hd4_pos]
      · rw [zero_div, Real.arctan_zero]; ring
      · linarith [hd4_pos]
    linarith
  set S := Real.sqrt (4 * (y1 * y1) * deltaY y1 y0 y2 2 d 2); set D4 := deltaX4 (y1 * y1) (y0 * y0)
    (y2 * y2) (2 * 2) (d * d) (2 * 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hdih_eq : dihY y1 y0 y2 2 d 2 = Real.arctan (S / D4) := by
    unfold dihY dihXf
    rw [show √(4 * (y1 * y1) * deltaX (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2)) = S
      from rfl, atn2_eq_arctan hS_pos]
    have hinv := Real.arctan_inv_of_pos (div_pos hS_pos hd4_pos); rw [inv_div] at hinv
    change Real.pi / 2 + Real.arctan (-D4 / S) = Real.arctan (S / D4); rw [neg_div,
      Real.arctan_neg]; linarith
  have hrat : 0.3335 ≤ S / D4 := Real.arctan_le_arctan_iff.mp (by linarith [arctan_03335_lt_0322])
  have hS_sq : S ^ 2 = 4 * (y1 * y1) * deltaY y1 y0 y2 2 d 2 := Real.sq_sqrt (by positivity)
  have hcm := four_x1_deltaX_add_deltaX4_sq (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2)
  have hSD : (0.3335 : ℝ) ^ 2 * D4 ^ 2 ≤ S ^ 2 := by
    have : 0.3335 * D4 ≤ S := (le_div_iff₀ hd4_pos).mp hrat
    nlinarith only [this, hd4_pos]
  have hprod : 199.9 * (4 * (y1 * y1)) ≤ upsX (y1 * y1) (y0 * y0) (2 * 2) * upsX (y1 * y1) (y2 * y2)
    (d * d) :=
    le_trans (by nlinarith only [hy1, hy1', hq, hx1a, hx1b])
      (mul_le_mul hu1 hu2 (by linarith only [hy1]) (le_trans (by linarith only [hy1]) hu1))
  have hΔ_ge : 20 ≤ deltaY y1 y0 y2 2 d 2 := by
    have hS2_eq : S ^ 2 + D4 ^ 2 = upsX (y1 * y1) (y0 * y0) (2 * 2) * upsX (y1 * y1) (y2 * y2) (d *
      d) := by rw [hS_sq]; exact hcm
    have hlow : (0.3335 : ℝ) ^ 2 * (199.9 * (4 * (y1 * y1))) ≤ (1 + 0.3335 ^ 2) * (4 * (y1 * y1) *
      deltaY y1 y0 y2 2 d 2) := by
      have := mul_le_mul_of_nonneg_left (hS2_eq.symm ▸ hprod) (by positivity : (0 : ℝ) ≤ 0.3335 ^
        2); linarith [hSD]
    have h4y1 : 0 < 4 * (y1 * y1) := by positivity
    have hbound := mul_le_mul_of_nonneg_right (by norm_num : 20 * (1 + (0.3335 : ℝ) ^ 2) ≤ (0.3335 :
      ℝ) ^ 2 * 199.9) h4y1.le
    nlinarith only [hlow, hbound, h4y1]
  rwa [hΔeq] at hΔ_ge

end Kepler.Text.Local.PentHexDirect
