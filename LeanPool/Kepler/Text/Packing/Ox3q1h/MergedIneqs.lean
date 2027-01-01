/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: ZtgSpine, MergedIneqs
module

public import LeanPool.Kepler.Text.Packing.Ox3q1h.OxMerge

/-!
# Symmetry Kit and `ZTG4` Spine Cluster Inequalities (`Kepler.Text.Packing.Ox3q1h.ZtgSpine`)

Provides 6-edge symmetry identities for `rhoX`, `deltaX`, `rad2Y`, `dihY`,
`beta_bumpA_y`, and `gamma4fgcy`, proves the `GLFVCVK4` / `ZTG4` quarter-spine
bounds (`ztg4w1_gamma_pos`), and discharges the `real_model_ztg4` and `qx` clauses
of the real cell-cluster model.
-/

@[expose] public section

/-! ### Section: `ZtgSpine` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

theorem rhoX_sym23P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 := by unfold rhoX; ring

theorem rhoX_sym26P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x6 x5 x4 x3 x2 := by unfold rhoX; ring

theorem deltaX_sym23P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 :=
  p25w4_deltaX_sym23 x1 x2 x3 x4 x5 x6

theorem rad2YP25_sym23P25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 :=
  p25w4_rad2YP25_sym23 y1 y2 y3 y4 y5 y6

theorem rad2YP25_sym26P25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y6 y5 y4 y3 y2 := by
  unfold rad2YP25 rad2XP25 rad2X; rw [rhoX_sym26P25, p25w4_deltaX_sym26]

theorem dihY_sym23P25 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e :=
  p25w4_dihY_sym23 a b c d e g

theorem dihY_sym26P25 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a g e d c b :=
  p25w4_dihY_sym26 a b c d e g

theorem beta_bumpA_y_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    betaBumpAYP25 y1 y2 y3 y4 y5 y6 = betaBumpAYP25 y1 y6 y5 y4 y3 y2 := by
  simp only [betaBumpAYP25]; ring

theorem gamma4fgcy_sym23P25 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y3 y2 y4 y6 y5 f :=
  p25w4_gamma4fgcy_sym23 y1 y2 y3 y4 y5 y6 f

private theorem p25w5_bump_mem (h : ℝ) (hlo : hminus ≤ h) (hhi : h ≤ hplus) :
    (0 : ℝ) ≤ bump h ∧ bump h ≤ 0.005 := by
  have hm := mi_hminus_prop.1; have hhp : hplus = 1.3254 := rfl; have hh0 : h0 = 1.26 := rfl
  have hp2 : (0 : ℝ) < (hplus - h0) ^ 2 := by norm_num [hhp, hh0]
  have hsq : (h - h0) ^ 2 ≤ (hplus - h0) ^ 2 := by
    have : 0 ≤ ((hplus - h0) - (h - h0)) * ((hplus - h0) + (h - h0)) := mul_nonneg (by linarith) (by
      linarith)
    linarith [show ((hplus - h0) - (h - h0)) * ((hplus - h0) + (h - h0)) = (hplus - h0) ^ 2 - (h -
      h0) ^ 2 by ring]
  have ht0 := div_nonneg (sq_nonneg (h - h0)) hp2.le
  have ht1 := (div_le_one hp2).mpr hsq
  unfold bump; constructor <;> linarith

theorem betaBumpLb_le_beta_bumpA_yP25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    betaBumpLb ≤ betaBumpAYP25 y1 y2 y3 y4 y5 y6 := by
  simp only [betaBumpAYP25]
  split_ifs with k1 _ _ k4 _ _
  · have := p25w5_bump_mem (y1 / 2) (by linarith [k1.1]) (by linarith [k1.2])
    have := p25w5_bump_mem (y4 / 2) (by linarith [k4.1]) (by linarith [k4.2])
    have : betaBumpLb = -0.005 := rfl; linarith
  all_goals norm_num [betaBumpLb]

theorem ineq_approxA_ztg4P25 (g : ℝ) (w t : ℕ) (m spine betaA rad2 : ℝ)
    (hgw : g / (w : ℝ) ≤ g / (t : ℝ)) (hbm : m * betaBumpLb ≤ betaA)
    (hcase : g / (w : ℝ) + m * betaBumpLb > spine ∨ rad2 > 2) :
    g / (t : ℝ) + betaA > spine ∨ rad2 > 2 :=
  hcase.imp (fun h => by linarith) id

theorem gamma_wtP25 (g : ℝ) (w t : ℕ) (hg : 0 ≤ g) (ht : t ≤ w) (htp : 0 < t) :
    g / (w : ℝ) ≤ g / (t : ℝ) := by
  rw [div_le_div_iff₀ (by exact_mod_cast lt_of_lt_of_le htp ht) (by exact_mod_cast htp)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hg

theorem ztg4w1_quarter_norm2hh (y1 y2 y3 y4 y5 y6 : ℝ)
    (h : norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2) :
    criticalEdgeY y1 ∧ y2 < 2 * hminus ∧ y3 < 2 * hminus ∧ y4 < 2 * hminus ∧
      y5 < 2 * hminus ∧ y6 < 2 * hminus := by
  have hm := mi_hminus_prop.1; have hm13 := mi_hminus_prop.2.1; have hhp : hplus = 1.3254 := rfl
  have hdif : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := fun u v hu hv => by
    nlinarith
  have hsq3 : (hplus - hminus) ^ 2 ≤ (2 * hminus - 2) ^ 2 := hdif _ _ (by linarith) (by linarith)
  unfold norm2hh at h
  have s1 := sq_nonneg (y1 - hminus - hplus); have s2 := sq_nonneg (y2 - 2)
  have s3 := sq_nonneg (y3 - 2); have s4 := sq_nonneg (y4 - 2)
  have s5 := sq_nonneg (y5 - 2); have s6 := sq_nonneg (y6 - 2)
  have hsub : ∀ y : ℝ, (y - 2) ^ 2 < (hplus - hminus) ^ 2 → y < 2 * hminus := fun y hy => by
    by_contra hge; linarith [hdif _ _ (by linarith) (by linarith : 2 * hminus - 2 ≤ y - 2)]
  have h1 : (y1 - hminus - hplus) ^ 2 < (hplus - hminus) ^ 2 := by linarith
  have h1' : (y1 - 2 * hminus) * (y1 - 2 * hplus) < 0 := by
    linarith [show (y1 - hminus - hplus) ^ 2 - (hplus - hminus) ^ 2 =
      (y1 - 2 * hminus) * (y1 - 2 * hplus) by ring]
  refine ⟨⟨by by_contra hc; nlinarith, by by_contra hc; nlinarith⟩,
    hsub y2 (by linarith), hsub y3 (by linarith), hsub y4 (by linarith),
    hsub y5 (by linarith), hsub y6 (by linarith)⟩

theorem ztg4w1_bumpA_nonneg (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : ¬ criticalEdgeY y1 ∨ criticalEdgeY y2 ∨ 2 * hminus ≤ y3 ∨
      2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 ∨ ¬ criticalEdgeY y4) :
    (0 : ℝ) ≤ betaBumpAYP25 y1 y2 y3 y4 y5 y6 := by
  simp only [betaBumpAYP25]
  split_ifs with k1 _ _ k4 _ _
  · rcases hd with h | ⟨h, _⟩ | h | h | h | h <;> first | exact absurd k1 h | exact absurd k4 h |
    linarith
  all_goals norm_num

theorem ztg4w1_gamma_pos (hG4 : bankGLFVCVK4) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8) (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2)
    (hany : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6) :
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  rcases hG4 y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' with
    hg | hn | hr
  · exact hg
  · obtain ⟨-, -, h3, h4, h5, h6⟩ := ztg4w1_quarter_norm2hh y1 y2 y3 y4 y5 y6 hn
    rcases hany with h | h | h | h <;> linarith
  · exact absurd hr (not_lt.mpr hrad.le)

theorem ztg4w1_finish (y1 y2 y3 y4 y5 y6 : ℝ) (g : ℝ) (w : ℕ) (m : ℝ)
    (hgw : g / (w : ℝ) ≤ g / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ))
    (hbm : m * betaBumpLb ≤ betaBumpAYP25 y1 y2 y3 y4 y5 y6)
    (hcase : g / (w : ℝ) + m * betaBumpLb > aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    g / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) + betaBumpAYP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 :=
  (ineq_approxA_ztg4P25 g w _ m _ _ _ hgw hbm hcase).resolve_right (not_lt.mpr hrad.le)

theorem ztg4w1_wlog4 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (h23 : ∀ a b c d e g : ℝ, P a b c d e g → P a c b d g e)
    (h26 : ∀ a b c d e g : ℝ, P a b c d e g → P a g e d c b)
    (hmin : ∀ a b c d e g : ℝ, b ≤ c → b ≤ e → b ≤ g → P a b c d e g)
    (y1 y2 y3 y4 y5 y6 : ℝ) : P y1 y2 y3 y4 y5 y6 := by
  have h53 : ∀ a b c d e g : ℝ, P a b c d e g → P a e g d b c := fun _ _ _ _ _ _ h => h26 _ _ _ _ _
    _ (h23 _ _ _ _ _ _ h)
  rcases le_total y2 y3 with h32 | h23l <;> rcases le_total y5 y6 with h56 | h65
  · rcases le_total y2 y5 with h25 | h52 <;> [exact hmin _ _ _ _ _ _ h32 h25 (h25.trans h56); exact
    h53 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h56 h52 (h52.trans h32))]
  · rcases le_total y2 y6 with h26l | h62 <;> [exact hmin _ _ _ _ _ _ h32 (h26l.trans h65) h26l;
    exact h26 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h65 (h62.trans h32) h62)]
  · rcases le_total y3 y5 with h35 | h53r <;> [exact h23 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h23l
    (h35.trans h56) h35); exact h53 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h56 (h53r.trans h23l) h53r)]
  · rcases le_total y3 y6 with h36 | h63 <;> [exact h23 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h23l h36
    (h36.trans h65)); exact h26 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h65 h63 (h63.trans h23l))]

/-- Affine lower score bound for the tetrahedral cell with one marked critical edge. -/
def ztg4w1P (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    rad2YP25 y1 y2 y3 y4 y5 y6 < 2 →
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        betaBumpAYP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6

theorem gamma4fgcy_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y6 y5 y4 y3 y2 f := by
  have hvol : volY y1 y2 y3 y4 y5 y6 = volY y1 y6 y5 y4 y3 y2 := by
    unfold volY volXf; rw [p25w4_deltaX_sym26]
  unfold gamma4fgcyP25 vol4fP25 solY
  rw [hvol, p25w4_dihY_sym26 y1 y6 y5 y4 y3 y2, p25w4_dihY_sym23 y6 y5 y1 y3 y2 y4,
    p25w4_dihY_sym23 y5 y1 y6 y2 y4 y3, p25w4_dihY_sym26 y1 y3 y2 y4 y6 y5,
    p25w4_dihY_sym23 y3 y2 y1 y6 y5 y4, p25w4_dihY_sym23 y2 y1 y3 y5 y4 y6,
    p25w4_dihY_sym23 y4 y3 y5 y1 y6 y2, p25w4_dihY_sym23 y3 y5 y4 y6 y2 y1,
    p25w4_dihY_sym23 y5 y4 y3 y2 y1 y6, p25w4_dihY_sym23 y4 y6 y2 y1 y3 y5,
    p25w4_dihY_sym23 y6 y2 y4 y3 y5 y1, p25w4_dihY_sym23 y2 y4 y6 y5 y1 y3,
    p25w4_dihY_sym23 y4 y5 y3 y1 y2 y6]
  ring

theorem ztg4w1_step1
    (hmain : ∀ (y1 y2 y3 y4 y5 y6 : ℝ),
      2 * hminus ≤ y1 → y1 ≤ 2 * hplus → 2 ≤ y2 → y2 ≤ Real.sqrt 8 →
      2 ≤ y3 → y3 ≤ Real.sqrt 8 → 2 ≤ y4 → y4 ≤ Real.sqrt 8 →
      2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
      y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → rad2YP25 y1 y2 y3 y4 y5 y6 < 2 →
      gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
          betaBumpAYP25 y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8) (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        betaBumpAYP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
  refine ztg4w1_wlog4 ztg4w1P ?_ ?_ ?_ y1 y2 y3 y4 y5 y6
      hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hrad
  · intro a b c d e g h ha ha' hc hc' hb hb' hd hd' hg hg' he he' hr
    rw [← gamma4fgcy_sym23P25 a b c d e g lmfun, ← wtcount6_y_sym23 a b c d e g,
      ← beta_bumpA_y_sym23 a b c d e g, ← dihY_sym23P25 a b c d e g]
    rw [rad2YP25_sym23P25] at hr
    exact h ha ha' hb hb' hc hc' hd hd' he he' hg hg' hr
  · intro a b c d e g h ha ha' hg hg' he he' hd hd' hc hc' hb hb' hr
    rw [← gamma4fgcy_sym26 a b c d e g lmfun, ← wtcount6_y_sym26 a b c d e g,
      ← beta_bumpA_y_sym26 a b c d e g, ← dihY_sym26P25 a b c d e g]
    rw [rad2YP25_sym26P25] at hr
    exact h ha ha' hb hb' hc hc' hd hd' he he' hg hg' hr
  · exact fun a b c d e g h1 h2 h3 ha ha' hb hb' hc hc' hd hd' he he' hg hg' hr =>
      hmain a b c d e g ha ha' hb hb' hc hc' hd hd' he he' hg hg' h1 h2 h3 hr

theorem ztg4w1_y2bound (hM : bankMKFKQWU) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hmin3 : y2 ≤ y3) (hmin5 : y2 ≤ y5) (hmin6 : y2 ≤ y6)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) : y2 < 2 * hminus := by
  let _ := hb2; let _ := hb3; let _ := hb5; let _ := hb6
  by_contra h2ge
  have h2lo : 2 * hminus ≤ y2 := not_lt.mp h2ge
  exact absurd (hM y1 y2 y3 y4 y5 y6 hb1 hb1' h2lo hb2' (h2lo.trans hmin3) hb3' hb4 hb4'
    (h2lo.trans hmin5) hb5' (h2lo.trans hmin6) hb6') (not_lt.mpr hrad.le)

open Classical in
theorem ztg4w1_ind_le (y : ℝ) : (if criticalEdgeY y then (1 : ℕ) else 0) ≤ 1 := by
  split_ifs <;> omega

theorem ztg4w1_main (hM : bankMKFKQWU) (hG4 : bankGLFVCVK4)
    (hZ1111 : bank_ZTGIJCF4_1_1_1_1) (hZ1110 : bankZTGIJCF4At1At1At1At0)
    (hZ1101 : bank_ZTGIJCF4_1_1_0_1) (hZ1100 : bankZTGIJCF4At1At1At0At0)
    (hZ1011 : bank_ZTGIJCF4_1_0_1_1) (hZ1010 : bankZTGIJCF4At1At0At1At0)
    (hZ1001 : bank_ZTGIJCF4_1_0_0_1) (hZ1000 : bankZTGIJCF4At1At0At0At0)
    (hZ0111 : bank_ZTGIJCF4_0_1_1_1) (hZ0110 : bankZTGIJCF4At0At1At1At0)
    (hZ0101 : bank_ZTGIJCF4_0_1_0_1) (hZ0100 : bankZTGIJCF4At0At1At0At0)
    (hZ0011 : bank_ZTGIJCF4_0_0_1_1) (hZ0010 : bankZTGIJCF4At0At0At1At0)
    (hZ0001 : bank_ZTGIJCF4_0_0_0_1) (hZ0000 : bankZTGIJCF4At0At0At0At0)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hmin3 : y2 ≤ y3) (hmin5 : y2 ≤ y5) (hmin6 : y2 ≤ y6)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        betaBumpAYP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
  classical
  have h2 := ztg4w1_y2bound hM y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4'
    hb5 hb5' hb6 hb6' hmin3 hmin5 hmin6 hrad
  have hc1 : criticalEdgeY y1 := ⟨hb1, hb1'⟩
  have hn2 : ¬ criticalEdgeY y2 := fun d => absurd h2 (not_lt.mpr d.1)
  have htp : 0 < wtcount6Y y1 y2 y3 y4 y5 y6 := by simp [wtcount6Y, wtcount3Y, hc1]
  have hgamma := ztg4w1_gamma_pos hG4 y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4'
    hb5 hb5' hb6 hb6' hrad
  let dec (y : ℝ) : {b : Bool // if b then 2 * hminus ≤ y else y < 2 * hminus} :=
    if h : 2 * hminus ≤ y then ⟨true, h⟩ else ⟨false, not_le.mp h⟩
  obtain ⟨b3, c3⟩ := dec y3; obtain ⟨b4, c4⟩ := dec y4
  obtain ⟨b5, c5⟩ := dec y5; obtain ⟨b6, c6⟩ := dec y6
  have hZ : bankZTGIJCF4tmpl b3.toNat b4.toNat b5.toNat b6.toNat :=
    match b3, b4, b5, b6 with
    | false, false, false, false => hZ0000 | false, false, false, true => hZ0001
    | false, false, true,  false => hZ0010 | false, false, true,  true => hZ0011
    | false, true,  false, false => hZ0100 | false, true,  false, true => hZ0101
    | false, true,  true,  false => hZ0110 | false, true,  true,  true => hZ0111
    | true,  false, false, false => hZ1000 | true,  false, false, true => hZ1001
    | true,  false, true,  false => hZ1010 | true,  false, true,  true => hZ1011
    | true,  true,  false, false => hZ1100 | true,  true,  false, true => hZ1101
    | true,  true,  true,  false => hZ1110 | true,  true,  true,  true => hZ1111
  have bnd : ∀ (b : Bool) (y : ℝ), 2 ≤ y → y ≤ Real.sqrt 8 →
      (if b then 2 * hminus ≤ y else y < 2 * hminus) →
      bankZTGIJCF4lo b.toNat ≤ y ∧ y ≤ bankZTGIJCF4hi b.toNat ∧
        (if criticalEdgeY y then (1 : ℕ) else 0) ≤ b.toNat := by
    rintro (_ | _) y hlo hhi hc
    · simp only [Bool.toNat_false, bankZTGIJCF4lo, bankZTGIJCF4hi, ↓reduceIte] at hc ⊢
      exact ⟨hlo, hc.le, by simp [show ¬ criticalEdgeY y from fun d => absurd hc (not_lt.mpr d.1)]⟩
    · simp only [Bool.toNat_true, one_ne_zero, bankZTGIJCF4lo, bankZTGIJCF4hi, ↓reduceIte] at hc ⊢
      exact ⟨hc, hhi, ztg4w1_ind_le y⟩
  obtain ⟨h3lo, h3hi, hw3⟩ := bnd b3 y3 hb3 hb3' c3
  obtain ⟨h4lo, h4hi, hw4⟩ := bnd b4 y4 hb4 hb4' c4
  obtain ⟨h5lo, h5hi, hw5⟩ := bnd b5 y5 hb5 hb5' c5
  obtain ⟨h6lo, h6hi, hw6⟩ := bnd b6 y6 hb6 hb6' c6
  have hin := hZ y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 h2.le h3lo h3hi h4lo h4hi h5lo h5hi h6lo h6hi
  have hmid : ∀ b : Bool, bankGenMid b.toNat = (b.toNat : ℝ) := fun b => by
    cases b <;> norm_num [bankGenMid]
  have hw_eq : (1 + bankGenMid b3.toNat + bankGenMid b4.toNat + bankGenMid b5.toNat +
      bankGenMid b6.toNat : ℝ) = ((1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat : ℕ) : ℝ) := by
    rw [hmid b3, hmid b4, hmid b5, hmid b6]; push_cast; ring
  have hwtle : wtcount6Y y1 y2 y3 y4 y5 y6 ≤ 1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat := by
    unfold wtcount6Y wtcount3Y; simp only [hc1, hn2, ↓reduceIte]; omega
  rw [hw_eq] at hin
  by_cases h0000 : b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0000
    simp only [Bool.toNat_false] at hin hwtle
    have hm0 : (if ((1 + 0 + 0 + 0 + 0 : ℕ) : ℝ) = 2 ∧ (0 : ℕ) = 1 then (1 : ℝ) else 0) = 0 := by
      norm_num
    rw [hm0] at hin
    refine ztg4w1_finish y1 y2 y3 y4 y5 y6 _ 1 0
      (by rw [show wtcount6Y y1 y2 y3 y4 y5 y6 = 1 by omega]) ?_ hin hrad
    have hn4 : ¬ criticalEdgeY y4 := fun d => absurd c4 (not_lt.mpr d.1)
    linarith [ztg4w1_bumpA_nonneg y1 y2 y3 y4 y5 y6 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      hn4)]
  · have hge : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 := by
      rcases (show b3 = true ∨ b4 = true ∨ b5 = true ∨ b6 = true by
        revert h0000; cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide) with rfl | rfl |
          rfl | rfl <;>
        [exact Or.inl c3; exact Or.inr (Or.inl c4); exact Or.inr (Or.inr (Or.inl c5)); exact Or.inr
          (Or.inr (Or.inr c6))]
    have run := fun (w : ℕ) (m : ℝ) hbm hle h =>
      ztg4w1_finish y1 y2 y3 y4 y5 y6 _ w m (gamma_wtP25 _ w _ (hgamma hge).le hle htp) hbm h hrad
    by_cases h0100 : b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0100
      simp only [Bool.toNat_false, Bool.toNat_true] at hin hwtle
      have hone : (if ((1 + 0 + 1 + 0 + 0 : ℕ) : ℝ) = 2 ∧ True then (1 : ℝ) else 0) = 1 := by
        norm_num
      rw [hone] at hin
      exact run 2 1 (by linarith [betaBumpLb_le_beta_bumpA_yP25 y1 y2 y3 y4 y5 y6]) hwtle hin
    · have hm0 : (if ((1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat : ℕ) : ℝ) = 2 ∧
          b4.toNat = 1 then (1 : ℝ) else 0) = 0 := by
        split_ifs with h2'
        · have h2n : 1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat = 2 := by exact_mod_cast h2'.1
          exact absurd (by revert h2n; have := h2'.2; revert this; cases b3 <;> cases b4 <;> cases
            b5 <;> cases b6 <;> decide) h0100
        · rfl
      rw [hm0] at hin
      have hdisj : ¬ criticalEdgeY y1 ∨ criticalEdgeY y2 ∨ 2 * hminus ≤ y3 ∨
          2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 ∨ ¬ criticalEdgeY y4 := by
        rcases (show b3 = true ∨ b5 = true ∨ b6 = true ∨ b4 = false by
          revert h0100; cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide) with rfl | rfl |
            rfl | rfl
        · exact Or.inr <| Or.inr <| Or.inl c3
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl c5
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl c6
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr fun d => absurd c4 (not_lt.mpr d.1)
      exact run _ 0 (by linarith [ztg4w1_bumpA_nonneg y1 y2 y3 y4 y5 y6 hdisj]) hwtle hin

theorem ztg4_ALT (hnl : packNonlinearNonOx3q1h) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8) (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        betaBumpAYP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 :=
  ztg4w1_step1 (ztg4w1_main (proj_bank_MKFKQWU hnl) (proj_bank_GLFVCVK4 hnl)
      (proj_bank_ZTGIJCF4_1_1_1_1 hnl) (proj_bank_ZTGIJCF4_1_1_1_0 hnl)
      (proj_bank_ZTGIJCF4_1_1_0_1 hnl) (proj_bank_ZTGIJCF4_1_1_0_0 hnl)
      (proj_bank_ZTGIJCF4_1_0_1_1 hnl) (proj_bank_ZTGIJCF4_1_0_1_0 hnl)
      (proj_bank_ZTGIJCF4_1_0_0_1 hnl) (proj_bank_ZTGIJCF4_1_0_0_0 hnl)
      (proj_bank_ZTGIJCF4_0_1_1_1 hnl) (proj_bank_ZTGIJCF4_0_1_1_0 hnl)
      (proj_bank_ZTGIJCF4_0_1_0_1 hnl) (proj_bank_ZTGIJCF4_0_1_0_0 hnl)
      (proj_bank_ZTGIJCF4_0_0_1_1 hnl) (proj_bank_ZTGIJCF4_0_0_1_0 hnl)
      (proj_bank_ZTGIJCF4_0_0_0_1 hnl) (proj_bank_ZTGIJCF4_0_0_0_0 hnl))
    y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hrad

theorem real_model_ztg4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, cc4 V u0 u1 f i →
      spine5CoefficientA + spine5CoefficientB * azimMcell V f u0 u1 i ≤ ggMcell V f u0 u1 i := by
  intro i h4
  rw [GG_MCELL_GENERAL V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 hr,
    c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
  obtain ⟨hb01, hb01', hb02, hlt02, hb03, hlt03, hb04, hlt04, hb06, hlt06, hb05, hlt05, hrad13, -⟩
    :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have le8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := by
    intro q hq
    rw [mi_sqrt8_eq]
    linarith
  exact (ztg4_ALT hnl _ _ _ _ _ _ hb01 hb01' hb02 (le8 _ hlt02) hb03 (le8 _ hlt03)
    hb04 (le8 _ hlt04) hb05 (le8 _ hlt05) hb06 (le8 _ hlt06) hrad13).le

theorem p25w8_gamma10_gamma11 (hnl : packNonlinearNonOx3q1h) (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1lo : 2 * hminus ≤ y1) (h1hi : y1 ≤ 2 * hplus) (h2lo : 2 ≤ y2) (h2hi : y2 < 2 * hminus)
    (h3lo : 2 ≤ y3) (h3hi : y3 < 2 * hminus) (h4lo : 2 * hminus ≤ y4) (h4hi : y4 ≤ Real.sqrt 8)
    (h5lo : 2 ≤ y5) (h5hi : y5 < 2 * hminus) (h6lo : 2 ≤ y6) (h6hi : y6 < 2 * hminus)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    0.0057 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
      betaBumpAYP25 y1 y2 y3 y4 y5 y6 + gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
  have h8 : ∀ y : ℝ, y < 2 * hminus → y ≤ Real.sqrt 8 := fun _ hy => hy.le.trans
    mi_two_hminus_le_sqrt8
  have hdelta : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    proj_bank_FWGKMBZ hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo (h8 _ h2hi) h3lo (h8 _ h3hi)
      (mi_two_le_two_hminus.trans h4lo) h4hi h5lo (h8 _ h5hi) h6lo (h8 _ h6hi)
  have h2le : (2 : ℝ) ≤ y1 := mi_two_le_two_hminus.trans h1lo
  have h2hm4 : 2 * hminus < 4 := by linarith [mi_hminus_prop.2.1]
  have h1lt4 : y1 < 4 := by
    have : 2 * hplus < 4 := by norm_num [hplus]
    linarith
  have hg3 : 0 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun :=
    cell3_from_ineq_thm (proj_cell3_bank hnl) y1 y2 y6 h2le h2lo h6lo
      (h1hi.trans mi_two_hplus_le_two_sqrt2) (h2hi.le.trans mi_two_hminus_le_two_sqrt2)
      (h6hi.le.trans mi_two_hminus_le_two_sqrt2)
      (Real.lt_sqrt_of_sq_lt (p25w8_rad2_eta2 y1 y2 y3 y4 y5 y6 h2le h2lo h6lo h1lt4
        (by linarith) (by linarith) hrad hdelta))
  have hgpos := ztg4w1_gamma_pos (proj_bank_GLFVCVK4 hnl) y1 y2 y3 y4 y5 y6 h1lo h1hi
    h2lo (h8 _ h2hi) h3lo (h8 _ h3hi) (mi_two_le_two_hminus.trans h4lo) h4hi
    h5lo (h8 _ h5hi) h6lo (h8 _ h6hi) hrad (Or.inr <| Or.inl h4lo)
  have hSub : 0.0057 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb +
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
    by_cases he134 : etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2
    · rcases proj_bank_QITNPEA5400790175b hnl y1 y2 y3 y4 y5 y6 h1lo h1hi
        h2lo h2hi.le h3lo h3hi.le h4lo h4hi h5lo h5hi.le h6lo h6hi.le with hq | hr | he <;>
        [linarith; exact absurd hr (not_lt.mpr hrad.le); linarith]
    · rcases proj_bank_QITNPEA5400790175a hnl y1 y2 y3 y4 y5 y6 h1lo h1hi
        h2lo h2hi.le h3lo h3hi.le h4lo h4hi h5lo h5hi.le h6lo h6hi.le with hq | hr | he <;>
        [linarith; exact absurd hr (not_lt.mpr hrad.le); exact absurd he he134]
  classical
  have hbm := betaBumpLb_le_beta_bumpA_yP25 y1 y2 y3 y4 y5 y6
  have hnc : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr
    hc.1)
  have hc1 : criticalEdgeY y1 := ⟨h1lo, h1hi⟩
  by_cases hc4 : criticalEdgeY y4 <;>
    (have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = if criticalEdgeY y4 then 2 else 1 := by
      simp [wtcount6Y, wtcount3Y, hc1, hnc _ h2hi, hnc _ h3hi, hc4, hnc _ h5hi, hnc _ h6hi]
     simp only [hwt, hc4, ↓reduceIte]; norm_num; linarith)

theorem real_model_gamma10 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ((cc4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
      ¬ cc4 V u0 u1 f (i + 1)) →
      0.0057 ≤ ggMcell V f u0 u1 i +
        gammaX V (ccCell V [u0, u1, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f (i + 1)]) := by
  intro i ⟨⟨h4, hnot⟩, ⟨⟨hd02, hd12⟩, hd03, hd13⟩, hno4'⟩
  obtain ⟨hb01, hb01', hb02, -, hb03, -, -, hlt04, hb06, -, hb05, -, hrad, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [GG_MCELL_GENERAL V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 hr,
    critical_weight1a V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4' ⟨hd03,
      hd13⟩,
    mcell3_gammaX_gamma3f V u0 u1 w0 n f (i + 1) hnl hp hs hr hnc hcey hsize hn hno4', mul_one,
    gamma4fgcy_sym23P25, wtcount6_y_sym23, beta_bumpA_y_sym23]
  exact p25w8_gamma10_gamma11 hnl _ _ _ _ _ _ hb01 hb01' hb03 hd03 hb02 hd02
    (by by_contra h; exact hnot ⟨hd02, hd12, hd03, hd13, not_le.mp h⟩)
    (by rw [mi_sqrt8_eq]; exact hlt04.le) hb06 hd12 hb05 hd13 (by rwa [← rad2YP25_sym23P25])

theorem real_model_gamma11 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ((cc4 V u0 u1 f (i + 1) ∧ ¬ (dist u0 (f (i + 1)) < 2 * hminus ∧
        dist u1 (f (i + 1)) < 2 * hminus ∧ dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
        dist u1 (f (i + 1 + 1)) < 2 * hminus ∧ dist (f (i + 1)) (f (i + 1 + 1)) < 2 * hminus)) ∧
      ((dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
        dist u0 (f (i + 1 + 1)) < 2 * hminus ∧ dist u1 (f (i + 1 + 1)) < 2 * hminus) ∧
      ¬ cc4 V u0 u1 f i) →
      0.0057 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u1, u0, f (i + 1)]) + ggMcell V f u0 u1 (i + 1) := by
  intro i ⟨⟨h4, hnot⟩, ⟨⟨hd03, hd13⟩, hd04, hd14⟩, hno4⟩
  obtain ⟨hb01, hb01', hb02, -, hb03, -, -, hlt04, hb06, -, hb05, -, hrad, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 ⟨hd03,
    hd13⟩,
    mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4,
    GG_MCELL_GENERAL V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4 hr,
    mul_one, add_comm]
  exact p25w8_gamma10_gamma11 hnl _ _ _ _ _ _ hb01 hb01' hb02 hd03 hb03 hd04
    (by by_contra h; exact hnot ⟨hd03, hd13, hd04, hd14, not_le.mp h⟩)
    (by rw [mi_sqrt8_eq]; exact hlt04.le) hb05 hd14 hb06 hd13 hrad

theorem leaf_CIHTIUM (V : Set V3) (u0 u1 u2 : V3) (hnl : packNonlinearNonOx3q1h)
    (hp : Packing V) (hs : saturated V) (hl' : leaf V [u0, u1, u2])
    (hcey : criticalEdgeY (dist u0 u1)) (hd1 : 2 * hminus ≤ dist u0 u2)
    (hd2 : 2 * hminus ≤ dist u1 u2) : False := by
  obtain ⟨-, -, -, -, -, hciht⟩ := hnl.1
  have hdom := LEAF_DOMAIN V [u0, u1, u2] hs hp hl'
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hdom
  obtain ⟨-, -, -, -, hd12hi, hd02hi, hd01hi, heta⟩ := hdom
  have hgt : etaAtEdgeLengths (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 > 2 :=
    hciht 1 1 1 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hcey.1 (by rw [mi_sqrt8_eq]; linarith) hd1 (by rw [mi_sqrt8_eq]; linarith)
      hd2 (by rw [mi_sqrt8_eq]; linarith)
  have hnn : 0 ≤ etaAtEdgeLengths (dist u0 u1) (dist u0 u2) (dist u1 u2) := Real.sqrt_nonneg _
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

private theorem p25w5_QITNPEA_9063653052 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hnl : packNonlinearNonOx3q1h) (h1lo : 2 * hminus ≤ y1) (h1hi : y1 ≤ 2 * hplus)
    (h2lo : 2 ≤ y2) (h2hi : y2 < 2 * hminus) (h3lo : 2 * hminus ≤ y3) (h3hi : y3 ≤ Real.sqrt 8)
    (h4lo : 2 ≤ y4) (h4hi : y4 ≤ Real.sqrt 8) (h5lo : 2 ≤ y5) (h5hi : y5 < 2 * hminus)
    (h6lo : 2 ≤ y6) (h6hi : y6 < 2 * hminus) (hrad : yOfX rad2X y1 y2 y3 y4 y5 y6 < 2) :
    0.0057 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
  classical
  have hc1 : criticalEdgeY y1 := ⟨h1lo, h1hi⟩
  have hnc : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr
    hc.1)
  have hwtR : (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) =
      1 + (if criticalEdgeY y3 then (1 : ℝ) else 0) + (if criticalEdgeY y4 then (1 : ℝ) else 0) :=
        by
    simp only [wtcount6Y, wtcount3Y, hc1, hnc _ h2hi, hnc _ h5hi, hnc _ h6hi, ↓reduceIte]
    push_cast; ring
  have go : ∀ d : ℝ,
      (gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / d > 0.0057 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2) →
      d = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) →
      0.0057 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
    rintro d (h | h) rfl
    · exact h
    · exact absurd h (not_lt.mpr hrad.le)
  by_cases hc3 : criticalEdgeY y3 <;> by_cases hc4 : criticalEdgeY y4
  · exact go _ (proj_bank_QITNPEA1_1_1 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le hc3.1 hc3.2 hc4.1
    hc4.2 h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; norm_num [bankGenMid, hc3, hc4])
  · by_cases h4s : y4 < 2 * hminus
    · exact go _ (proj_bank_QITNPEA1_1_0 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le hc3.1 hc3.2 h4lo
      h4s.le h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; simp [bankGenMid, hc3, hc4])
    · exact go _ (proj_bank_QITNPEA1_1_2 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le hc3.1 hc3.2 (by
      by_contra h; exact hc4 ⟨not_lt.mp h4s, le_of_not_ge h⟩) h4hi h5lo h5hi.le h6lo h6hi.le) (by
      rw [hwtR]
      simp [bankGenMid, hc3, hc4])
  · have h3big : 2 * hplus ≤ y3 := le_of_not_gt fun h => hc3 ⟨h3lo, h.le⟩
    exact go _ (proj_bank_QITNPEA1_2_1 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le h3big h3hi
      hc4.1 hc4.2 h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; norm_num [bankGenMid, hc3, hc4])
  · have h3big : 2 * hplus ≤ y3 := by by_contra h; exact hc3 ⟨h3lo, le_of_not_ge h⟩
    by_cases h4s : y4 < 2 * hminus
    · exact go _ (proj_bank_QITNPEA1_2_0 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le h3big h3hi h4lo
      h4s.le h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; simp [bankGenMid, hc3, hc4])
    · exact go _ (proj_bank_QITNPEA1_2_2 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le h3big h3hi (by
      by_contra h; exact hc4 ⟨not_lt.mp h4s, le_of_not_ge h⟩) h4hi h5lo h5hi.le h6lo h6hi.le) (by
      rw [hwtR]
      simp [bankGenMid, hc3, hc4])

private theorem p25w5_wtcount6Y_perm (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y5 y6 y4 y2 y3 := by
  unfold wtcount6Y wtcount3Y
  omega

private theorem p25w5_gamma4fgcy_perm (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y5 y6 y4 y2 y3 f := by
  rw [gamma4fgcy_sym23P25, gamma4fgcy_sym26]

private theorem p25w5_rad2YP25_perm (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y5 y6 y4 y2 y3 := by
  rw [rad2YP25_sym23P25, rad2YP25_sym26P25]

theorem real_model_gamma8 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ((cc4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      ¬ (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus)) →
      0.0057 ≤ ggMcell V f u0 u1 i := by
  rintro i ⟨⟨h4, -⟩, ⟨hd02, hd12⟩, hnotboth⟩
  rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    (fun ⟨_, h3, h5, _⟩ => hnotboth ⟨h3, h5⟩) hr]
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, hd03hi, hd23lo, hd23hi, hd12lo, -, hd13lo, hd13hi, hrad2lt,
    -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have le8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := by
    intro q hq
    rw [mi_sqrt8_eq]
    exact hq.le
  by_cases hB : dist u1 (f (i + 1)) < 2 * hminus
  · have hA : 2 * hminus ≤ dist u0 (f (i + 1)) := by by_contra h; exact hnotboth ⟨not_le.mp h, hB⟩
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd02lo hd02 hA (le8 _ hd03hi)
      hd23lo (le8 _ hd23hi) hd13lo hB hd12lo hd12 hrad2lt).le
  · have hA : dist u0 (f (i + 1)) < 2 * hminus := by
      by_contra h
      exact leaf_CIHTIUM V u0 u1 (f (i + 1)) hnl hp hs (LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr)
        hcey (not_lt.mp h) (not_lt.mp hB)
    rw [gamma4fgcy_sym26, wtcount6_y_sym26]
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd12lo hd12 (not_lt.mp hB)
      (le8 _ hd13hi) hd23lo (le8 _ hd23hi) hd03lo hA hd02lo hd02
      (by rwa [show yOfX rad2X _ _ _ _ _ _ = rad2YP25 _ _ _ _ _ _ from rfl, ←
        rad2YP25_sym26P25])).le

theorem real_model_gamma8b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ((cc4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
      ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)) →
      0.0057 ≤ ggMcell V f u0 u1 i := by
  rintro i ⟨⟨h4, -⟩, ⟨hd03, hd13⟩, hnotboth⟩
  rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    (fun ⟨⟨h2, h6⟩, _⟩ => hnotboth ⟨h2, h6⟩) hr]
  obtain ⟨hlo1, hhi1, hd02lo, hd02hi, hd03lo, -, hd23lo, hd23hi, hd12lo, hd12hi, hd13lo, -, hrad2lt,
    -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have le8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := by
    intro q hq
    rw [mi_sqrt8_eq]
    exact hq.le
  by_cases hC : dist u0 (f i) < 2 * hminus
  · have hD : 2 * hminus ≤ dist u1 (f i) := by by_contra h; exact hnotboth ⟨hC, not_le.mp h⟩
    rw [p25w5_gamma4fgcy_perm, p25w5_wtcount6Y_perm]
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd13lo hd13 hD (le8 _ hd12hi)
      hd23lo (le8 _ hd23hi) hd02lo hC hd03lo hd03
      (by rwa [show yOfX rad2X _ _ _ _ _ _ = rad2YP25 _ _ _ _ _ _ from rfl, ←
        p25w5_rad2YP25_perm])).le
  · have hD : dist u1 (f i) < 2 * hminus := by
      by_contra h
      exact leaf_CIHTIUM V u0 u1 (f i) hnl hp hs (LEAF_RANK_LEAF V u0 u1 w0 n f i hr)
        hcey (not_lt.mp hC) (not_lt.mp h)
    rw [gamma4fgcy_sym23P25, wtcount6_y_sym23]
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd03lo hd03 (not_lt.mp hC)
      (le8 _ hd02hi) hd23lo (le8 _ hd23hi) hd12lo hD hd13lo hd13
      (by rwa [show yOfX rad2X _ _ _ _ _ _ = rad2YP25 _ _ _ _ _ _ from rfl, ←
        rad2YP25_sym23P25])).le

theorem real_model_gaz9 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ((cc4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) →
      0.213849 - 0.119482 * azimMcell V f u0 u1 i ≤ ggMcell V f u0 u1 i := by
  intro i ⟨⟨h4, hnot5⟩, ⟨hd02, hd12⟩, hd03, hd13⟩
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, -, hd23lt, hd12lo, -, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hazimD := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4
  set y1 := dist u0 u1; set y2 := dist u0 (f i); set y3 := dist u0 (f (i + 1))
  set y4 := dist (f i) (f (i + 1)); set y5 := dist u1 (f (i + 1)); set y6 := dist u1 (f i)
  have b4 : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hd23lt.le
  have hhmp : hminus ≤ hplus := by have : hplus = 1.3254 := rfl; linarith [mi_hminus_prop.2.1]
  have hb1 := p25w5_bump_mem (y1 / 2) (by linarith) (by linarith)
  have hnc' : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr
    hc.1)
  have hblb : betaBumpLb = -0.005 := rfl
  have hgamE : gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := rfl
  by_cases hc4 : criticalEdgeY y4
  · have hb4 := p25w5_bump_mem (y4 / 2) (by linarith [hc4.1]) (by linarith [hc4.2])
    rw [GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 ⟨hd02, hd12⟩ hd03
      hd13 hc4 hr, hazimD]
    change _ ≤ gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / 2 + bump (y1 / 2) - bump (y4 / 2); rw [hgamE]
    rcases proj_bank_QITNPEA2134082733 hnl y1 y2 y3 y4 y5 y6
      hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le hc4.1 b4 hd13lo hd13.le hd12lo hd12.le with h | h <;>
      [linarith [hb1.1, hb4.2, hblb]; exact absurd h (not_lt.mpr hrad2lt.le)]
  · have hd23big : 2 * hplus < y4 := by
      by_cases hsm : y4 < 2 * hminus <;>
        [exact absurd ⟨hd02, hd12, hd03, hd13, hsm⟩ hnot5; exact not_le.mp fun hle => hc4 ⟨not_lt.1
          hsm, hle⟩]
    have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = 1 := by
      simp [wtcount6Y, wtcount3Y, hcey, hnc' _ hd02, hnc' _ hd03, hc4, hnc' _ hd13, hnc' _ hd12]
    rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 (fun hc => hc4
      hc.2.2.2) hr, hazimD]
    change _ ≤ gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ)
    rw [hwt, hgamE]; norm_num
    by_cases hT : 0.213849 - 0.119482 * dihY y1 y2 y3 y4 y5 y6 ≤ betaBumpLb
    · rcases proj_bank_QITNPEA9939613598 hnl y1 y2 y3 y4 y5 y6
        hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le hd23big.le b4 hd13lo hd13.le hd12lo hd12.le with h |
          h <;>
        [linarith; exact absurd h (not_lt.mpr hrad2lt.le)]
    · rcases proj_bank_QITNPEA2134082733 hnl y1 y2 y3 y4 y5 y6
        hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le (by linarith) b4 hd13lo hd13.le hd12lo hd12.le with
          h | h <;>
        [linarith [not_le.mp hT]; exact absurd h (not_lt.mpr hrad2lt.le)]

theorem real_model_azim2 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ((cc4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
      2 * hplus < dist (f i) (f (i + 1))) →
      0.00457511 + 0.00609451 * azimMcell V f u0 u1 i ≤ ggMcell V f u0 u1 i := by
  rintro i ⟨⟨h4, -⟩, ⟨⟨hd02, hd12⟩, hd03, hd13⟩, hd23big⟩
  have hnc4 : ¬ criticalEdgeY (dist (f i) (f (i + 1))) := fun hc => absurd hd23big (not_lt.mpr hc.2)
  have hnc' : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr
    hc.1)
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 1 := by
    simp [wtcount6Y, wtcount3Y, hcey, hnc' _ hd02, hnc' _ hd03, hnc4, hnc' _ hd13, hnc' _ hd12]
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, -, hd23lt, hd12lo, -, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rcases proj_bank_QITNPEA9939613598 hnl _ _ _ _ _ _ hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le
      hd23big.le (by rw [mi_sqrt8_eq]; exact hd23lt.le) hd13lo hd13.le hd12lo hd12.le with h | h
  · rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
        (fun hc => hnc4 hc.2.2.2) hr, hwt,
      c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
    norm_num; change _ ≤ gamma4fgcy _ _ _ _ _ _ _; linarith
  · exact absurd h (not_lt.mpr hrad2lt.le)

private theorem p25w1_setSum_insert {α : Type*} {s : Set α} {a : α} (ha : a ∉ s)
    (hs : s.Finite) (f : α → ℝ) : setSum (insert a s) f = f a + setSum s f := by
  classical
  simp only [setSum, hs, hs.insert a, ↓reduceDIte, Set.Finite.toFinset_insert]
  exact Finset.sum_insert (by simpa using ha)

theorem CC_3_SUM_SET (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hno4 : ¬ cc4 V u0 u1 f i) (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) :
    {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} =
      insert (ccCell V [u0, u1, f i]) (insert (ccCell V [u1, u0, f (i + 1)])
        {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}) := by
  let _ := hnl; let _ := hsize; let _ := h0; let _ := h1; let _ := hper; let _ := hcey
  obtain ⟨-, -, hsubA, hsubB, -⟩ :=
    NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i
      hp hs hr hnc rfl hn (by simpa [cc4, elV] using hno4)
  obtain ⟨-, hleafA, -, -, e0A, e1A, -, -, -⟩ := p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  obtain ⟨-, hleafB, -, -, e0B, e1B, -, -, -⟩ := p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn
    hno4
  have hedgeA : ({u0, u1} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
    have hE := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hleafA; rwa [e0A, e1A] at hE
  have hedgeB : ({u0, u1} : Set V3) ∈ edgeX V (ccCell V [u1, u0, f (i + 1)]) := by
    have hE := STEM_EDGEX (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
    rwa [e0B, e1B, Set.pair_comm] at hE
  ext X; simp only [Set.mem_insert_iff]
  refine ⟨fun hX => ?_, fun h => by
    rcases h with rfl | rfl | ⟨hm, he, hsub, -, -⟩
    · exact ⟨CC_CELL_IN_MCELL_SET hs hp hleafA, hedgeA, hsubA⟩
    · exact ⟨CC_CELL_IN_MCELL_SET hs hp hleafB, hedgeB, hsubB⟩
    · exact ⟨hm, he, hsub⟩⟩
  by_cases hXa : X = ccCell V [u0, u1, f i]
  · exact Or.inl hXa
  · by_cases hXb : X = ccCell V [u1, u0, f (i + 1)]
    · exact Or.inr (Or.inl hXb)
    · exact Or.inr (Or.inr ⟨hX.1, hX.2.1, hX.2.2, hXa, hXb⟩)

theorem CC_3_SUM_fn (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (fn : Set V3 → ℝ) (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hno4 : ¬ cc4 V u0 u1 f i) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} fn =
      fn (ccCell V [u0, u1, f i]) + fn (ccCell V [u1, u0, f (i + 1)]) +
        setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} fn := by
  have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} : Set (Set V3)).Finite :=
    (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl).subset fun _ hz => ⟨hz.1, hz.2.1⟩
  have hne : ccCell V [u0, u1, f i] ≠ ccCell V [u1, u0, f (i + 1)] := by
    simpa [elV] using (NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i
      hp hs hr hnc rfl hn (by simpa [cc4, elV] using hno4)).2.2.2.2
  rw [CC_3_SUM_SET V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr,
    p25w1_setSum_insert (by simp [hne]) (hfinR.insert _) fn,
    p25w1_setSum_insert (by simp) hfinR fn]
  ring

theorem EDGE_IMP_K23 (V : Set V3) (X : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hno4 : ¬ cc4 V u0 u1 f i) (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) (hm : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (hX : X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))) :
    ∃ k v1 v2, barV V 3 [u0, u1, v1, v2] ∧ (k = 2 ∨ k = 3) ∧
      X = mcell k V [u0, u1, v1, v2] := by
  let _ := hnl; let _ := hn; let _ := hsize; let _ := h0; let _ := h1; let _ := hper; let _ := hnc;
    let _ := hcey; let _ := hr
  obtain ⟨k, ul, rfl, hbar⟩ := hm
  have mk : ∀ vl, barV V 3 vl → u0 = vl.getD 0 0 → u1 = vl.getD 1 0 →
      ∃ v1 v2, [u0, u1, v1, v2] = vl := fun vl hbvl hu0 hu1 => by
    obtain ⟨a, b, c, d, rfl⟩ := BARV_3_EXPLICIT V vl hbvl
    change u0 = a at hu0
    change u1 = b at hu1
    exact ⟨c, d, by rw [hu0, hu1]⟩
  rcases (show k ≤ 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with hk | rfl | rfl | hk
  · rw [BumpP4.EDGE_IMP_K2 V ul k hs hp hbar hk] at he; exact absurd he (Set.notMem_empty _)
  · obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL2_EDGE_FIRST hs hp hbar he
    obtain ⟨v1, v2, hv⟩ := mk vl hbvl hu0 hu1
    exact ⟨2, v1, v2, hv ▸ hbvl, Or.inl rfl, by simp [mcell, hcell, hv]⟩
  · obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL3_EDGE_FIRST hs hp hbar he
    obtain ⟨v1, v2, hv⟩ := mk vl hbvl hu0 hu1
    exact ⟨3, v1, v2, hv ▸ hbvl, Or.inr rfl, by simp [mcell, hcell, hv]⟩
  · have hmc : mcell k V ul = mcell4 V ul := by unfold mcell; split_ifs <;> first | rfl | omega
    rw [hmc] at he hX; exact absurd ⟨ul, hbar, he, hX⟩ hno4

theorem CC_2_PROPS (V : Set V3) (X : Set V3) (u0 u1 : V3) (vl : List V3)
    (hnl : packNonlinearNonOx3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell2 V vl) (he : {u0, u1} ∈ edgeX V X)
    (hb : barV V 3 vl) :
    ¬ nullSet X ∧
      gammaX V X lmfun =
        gamma2DivAzimuthAtSquaredLength (h0cut (dist u0 u1)) (dist u0 u1 *
          dist u0 u1) * dihX V X (u0, u1) ∧
      0 < dihX V X (u0, u1) ∧ 0.008 * dihX V X (u0, u1) < gammaX V X lmfun := by
  let _ := hnl; subst hX
  have hnu : ¬ nullSet (mcell2 V vl) := fun hnull => by
    have hempt := BumpP4.RIJRIED V vl 2 (BumpP4.MCELL2 V vl ▸ hnull)
    rw [BumpP4.MCELL2, hempt] at he; exact Set.notMem_empty _ he
  have hed := BumpP4.MCELL2_EDGE V vl _ hs hp hb he
  have he' : ({elV vl 0, elV vl 1} : Set V3) ∈ edgeX V (mcell2 V vl) := hed ▸ he
  obtain ⟨-, hG⟩ := GAMMAX_GAMMA2_X V (mcell2 V vl) vl
    _ _ _ _ _ _ hs hp hb rfl hnu rfl rfl rfl rfl rfl rfl
  have hfan := notcoplanar_imp_notcollinear_fan (NOT_COPLANAR_EXTREME_MCELL2 V vl hp hs hb hnu)
  have hdih : dihX V (mcell2 V vl) (elV vl 0, elV vl 1) =
      dihY (dist (elV vl 0) (elV vl 1)) (dist (elV vl 0) (mxi V vl))
        (dist (elV vl 0) (omegaListN V vl 3)) (dist (mxi V vl) (omegaListN V vl 3))
        (dist (elV vl 1) (omegaListN V vl 3)) (dist (elV vl 1) (mxi V vl)) := by
    rw [MCELL2_DIHX V _ vl hs hp hb rfl hnu, DIHV_EQ_DIH_Y_4PT_B _ _ _ _ hfan.2.1 hfan.2.2]
  have hy1u : dist (elV vl 0) (elV vl 1) = dist u0 u1 := by
    rcases pair_eq_pair_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact dist_comm _ _]
  have hdihu : dihX V (mcell2 V vl) (elV vl 0, elV vl 1) = dihX V (mcell2 V vl) (u0, u1) := by
    rcases pair_eq_pair_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact DIHX_SYM V _ _ _ hp hs ⟨2, vl, (BumpP4.MCELL2 V vl).symm, hb⟩ he'
  have hpos : 0 < dihX V (mcell2 V vl) (u0, u1) :=
    hdihu ▸ MCELL2_DIHX_POS V (mcell2 V vl) vl hs hp hb rfl he'
  have h008 : (0.008 : ℝ) <
    gamma2DivAzimuthAtSquaredLength (h0cut (dist u0 u1)) (dist u0 u1 * dist u0 u1) :=
    bank_GRKIBMPAV2_proof (dist u0 u1) 1 1 1 1 1 (mi_two_le_two_hminus.trans hcey.1) hcey.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgeq : gammaX V (mcell2 V vl) lmfun =
      gamma2DivAzimuthAtSquaredLength (h0cut (dist u0 u1)) (dist u0 u1 * dist u0 u1) *
        dihX V (mcell2 V vl) (u0, u1) := by rw [hG, ← hdih, hy1u, hdihu]
  exact ⟨hnu, hgeq, hpos, hgeq ▸ mul_lt_mul_of_pos_right h008 hpos⟩

theorem MCELL2_CRITICAL_WEIGHT1 (V : Set V3) (X : Set V3) (u0 u1 : V3) (vl : List V3)
    (hnl : packNonlinearNonOx3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell2 V vl) (he : {u0, u1} ∈ edgeX V X)
    (hb : barV V 3 vl) : criticalWeight V X = 1 := by
  let _ := hnl; subst hX
  have hed := BumpP4.MCELL2_EDGE V vl _ hs hp hb he
  have hCE : criticalEdgeX V (mcell2 V vl) = {({u0, u1} : Set V3)} := by
    ext e; simp only [criticalEdgeX, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl, hEd, -, -⟩
      exact (BumpP4.MCELL2_EDGE V vl _ hs hp hb hEd).trans hed.symm
    · rintro rfl
      exact ⟨u0, u1, rfl, he, by rw [HL_2]; linarith [hcey.1], by rw [HL_2]; linarith [hcey.2]⟩
  simp [criticalWeight, hCE]

theorem MCELL3_CRITICAL_WEIGHT (V : Set V3) (X : Set V3) (u0 u1 v1 v2 : V3)
    (hnl : packNonlinearNonOx3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell3 V [u0, u1, v1, v2])
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 [u0, u1, v1, v2]) :
    criticalWeight V X = 1 / (wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1)) := by
  let _ := hnl; subst hX
  refine p25w6_weight3_core V u0 u1 v1 v2 hp hs (fun hnull => ?_) hcey he hb
  have hempt := BumpP4.RIJRIED V [u0, u1, v1, v2] 3 (BumpP4.MCELL3 V _ ▸ hnull)
  rw [BumpP4.MCELL3, hempt] at he; exact Set.notMem_empty _ he

end Kepler.Text
end

/-! ### Section: `MergedIneqs` -/
section
/-!
# Kepler.Text.Packing.Ox3q1h.MergedIneqs

First half of the real cell-cluster model assembly: 2/3-cell `gamma`/`azim`
bounds and `cc_real_model` inequality clauses feeding `Ox3q1h.RealModel`.
-/


namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem p25w6_dihY_swap (y1 y2 y6 : ℝ) :
    dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 =
      dihY y1 (Real.sqrt 2) y6 (Real.sqrt 2) y2 (Real.sqrt 2) :=
  (p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6).trans
    (p25w4_dihY_sym23 y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2)

private theorem p25w6_dihXf_bridge (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) *
        dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  set d := deltaX x1 x2 x3 x4 x5 x6
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  have hA : 0 < Real.sqrt (4 * x1 * d) := Real.sqrt_pos.mpr (by positivity)
  have hdih : dihXf x1 x2 x3 x4 x5 x6 = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * x1 * d)) :=
    by
    unfold dihXf; rw [p25w_atn2_eq_arctan hA, neg_div, Real.arctan_neg]; ring
  rw [hdih]; unfold dihXDivSqrtdeltaPosbranch; dsimp only
  set z := Real.sqrt (4 * x1 * d) / d4
  have harg : 0 < 4 * x1 * d / d4 ^ 2 := by positivity
  have hsqd : Real.sqrt (4 * x1 * d / d4 ^ 2) = z := by
    rw [show 4 * x1 * d / d4 ^ 2 = z ^ 2 by
      simp only [z, div_pow]; rw [Real.sq_sqrt (by positivity)]]
    exact Real.sqrt_sq (by positivity)
  have hmat : matan (4 * x1 * d / d4 ^ 2) = Real.arctan z / z := by
    simp only [matan, harg.ne', harg, ↓reduceIte, hsqd]
  have hcomp : Real.arctan z = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * x1 * d)) := by
    rw [← Real.arctan_inv_of_pos (div_pos hd4 hA)]; congr 1; simp only [z]; field_simp
  have hsq : Real.sqrt d * Real.sqrt (4 * x1) = Real.sqrt (4 * x1 * d) := by
    rw [mul_comm, ← Real.sqrt_mul (by positivity)]
  rw [← hcomp, hmat]; simp only [z]
  change _ = Real.sqrt d * (Real.sqrt (4 * x1) / d4 *
    (Real.arctan (Real.sqrt (4 * x1 * d) / d4) / (Real.sqrt (4 * x1 * d) / d4)))
  field_simp [(Real.sqrt_pos.mpr hd).ne', hd4.ne']; exact hsq.symm

private theorem p25w6_dihY_bridge (y4 y5 y6 : ℝ)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2) :
    dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2) =
      Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) *
        yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd : deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 = deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)
    := by
    simp only [deltaX]; ring
  have hD : 0 < deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 :=
    hd ▸ (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het).2
  have hd4 : 0 < deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [show deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 = y4 * y4 * (y5 * y5 + y6 * y6 - y4 * y4)
      by
      simp only [deltaX4]; ring]
    have hlt := (mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het).1
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    exact mul_pos (by positivity) (by nlinarith)
  have hX : yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 =
      dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by unfold yOfX; rw [hs2]; rfl
  have hunf : dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2) =
      dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by unfold dihY; rw [hs2]
  rw [hX, hunf, ← hd]
  exact p25w6_dihXf_bridge (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 (by positivity) hD hd4

private theorem p25w6_undiv_gamma3_nn (y4 y5 y6 w w' : ℝ) (hw' : 0 < w')
    (hg : 0 ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * hminus)
    (het : etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2) (hwle : w' ≤ w)
    (hbank : 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2)
        (Real.sqrt 2) y4 y5 y6 <
      yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
        (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w) :
    0.008 * dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2) <
      gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w' := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8a : y4 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h4'
  have h8b : y5 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h5'
  have h8c : y6 ≤ Real.sqrt 8 := h6'.trans mi_two_hminus_le_sqrt8
  have hDpos := (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h8a h5 h8b h6 h8c het).2
  have hcut6 : h0cut y6 = 1 := by simp [h0cut, h6'.trans mi_two_hminus_le_two_h0]
  have hgamma : gamma3f y4 y5 y6 (Real.sqrt 2) lmfun =
      Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) *
        yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
          (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
    have hG := mi_gamma3f_gamma3f_x_div_sqrtdelta 2 2 2 y4 y5 y6 h4 h5 h6 h4' h5'
      (mi_sqrt8_eq ▸ h8c) het
    rw [hcut6] at hG; unfold yOfX; rw [hs2, hG]; ring
  have hdih := p25w6_dihY_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hmul := mul_lt_mul_of_pos_left hbank (Real.sqrt_pos.mpr hDpos)
  have hR : Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) *
      (yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
        (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w) =
      gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w := by rw [← mul_div_assoc, ← hgamma]
  have hmono := div_le_div_of_nonneg_left hg hw' hwle
  linarith [hdih, hmul, hR]

private theorem p25w6_cell3_008_aux (hb : cell3Bank) :
    ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 → y1 ≤ 2 * hplus →
      y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 → etaAtEdgeLengths y1 y2 y6 < Real.sqrt 2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
  have sorted : ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 →
      y1 ≤ 2 * hplus → y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
      etaAtEdgeLengths y1 y2 y6 < Real.sqrt 2 → y6 ≤ y2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
    intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
    classical
    have h2le : 2 ≤ y1 := mi_two_le_two_hminus.trans h1
    have h1_22 : y1 ≤ 2 * Real.sqrt 2 := h1'.trans mi_two_hplus_le_two_sqrt2
    have h8a : y1 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h1_22
    have h8b : y2 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h2'
    have h8c : y6 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h6'
    have hups := (mi_ETA_Y_BOUNDS y1 y2 y6 h2le h8a h2 h8b h6 h8c het).1
    have hq0 : 0 ≤ (y1 * y1) * (y2 * y2) * (y6 * y6) / upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
      div_nonneg (by positivity) hups.le
    have het2 : etaAtEdgeLengths y1 y2 y6 ^ 2 < 2 := by
      have hq2 := (Real.sqrt_lt_sqrt_iff hq0).mp het
      rwa [show etaAtEdgeLengths y1 y2 y6 ^ 2 = (y1 * y1) * (y2 * y2) * (y6 * y6) /
        upsX (y1 * y1) (y2 * y2) (y6 * y6) from Real.sq_sqrt hq0]
    have hg := cell3_from_ineq_thm hb y1 y2 y6 h2le h2 h6 h1_22 h2' h6' het
    have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
    rcases lt_or_ge y2 (2 * hminus) with h2lt | h2ge
    · have h6lt : y6 < 2 * hminus := hle.trans_lt h2lt
      have hcut2 : h0cut y2 = 1 := by simp [h0cut, h2lt.le.trans mi_two_hminus_le_two_h0]
      have hw : wtcount3Y y1 y2 y6 = 1 := by
        have hc2 : ¬ criticalEdgeY y2 := fun hc => absurd hc.1 (not_le.mpr h2lt)
        have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
        simp [wtcount3Y, hc1, hc2, hc6]
      rcases hb.2.2.2.1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h1' h2 h2lt.le h6 h6lt.le with hbank | _
      · have h := p25w6_undiv_gamma3_nn y1 y2 y6 1 1 one_pos hg h2le h2 h6 h1_22 h2' h6lt.le
          het le_rfl (by simpa [hcut2] using hbank)
        rw [← p25w6_dihY_swap] at h; rw [hw]; simpa using h.le
      · linarith
    · have h6lt : y6 < 2 * hminus := by_contra fun h => by
        linarith [hb.2.2.2.2.2 1 1 1 y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
          h1 h8a h2ge h8b (not_lt.mp h) h8c]
      have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
      rcases hb.2.2.2.2.1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h8a h2ge h8b h6 h6lt.le with hbank | _
      · by_cases h2c : criticalEdgeY y2
        · have hw : wtcount3Y y1 y2 y6 = 2 := by simp [wtcount3Y, hc1, h2c, hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 2 two_pos hg h2le h2 h6 h1_22 h2' h6lt.le
            het le_rfl hbank
          rw [← p25w6_dihY_swap] at h; rw [hw]; simpa using h.le
        · have hw : wtcount3Y y1 y2 y6 = 1 := by simp [wtcount3Y, hc1, h2c, hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 1 one_pos hg h2le h2 h6 h1_22 h2' h6lt.le
            het (by norm_num) hbank
          rw [← p25w6_dihY_swap] at h; rw [hw]; simpa using h.le
      · linarith
  intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het
  rcases le_or_gt y6 y2 with hle | hlt
  · exact sorted y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
  · have het' : etaAtEdgeLengths y1 y6 y2 < Real.sqrt 2 := (mi_eta_y_sym y1 y2 y6).2 ▸ het
    have h := sorted y1 y6 y2 h1 h6 h2 h1' h6' h2' het' hlt.le
    have hweight : wtcount3Y y1 y2 y6 = wtcount3Y y1 y6 y2 := by
      unfold wtcount3Y
      omega
    rw [p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6,
      (mi_gamma3f_sym y1 y2 y6).1, hweight]
    exact h

theorem MCELL3_008 (V : Set V3) (X : Set V3) (u0 u1 : V3) (ul : List V3)
    (hnl : packNonlinearNonOx3q1h) (hp : Packing V) (hs : saturated V)
    (hX : X = mcell3 V ul) (hcey : criticalEdgeY (dist u0 u1))
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 ul) :
    0.008 * dihX V X (u0, u1) ≤
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X := by
  subst hX
  have hnu : ¬ nullSet (mcell3 V ul) := fun hnull => by
    rw [BumpP4.MCELL3] at hnull
    have hempt := BumpP4.RIJRIED V ul 3 hnull
    rw [← BumpP4.MCELL3] at hempt; rw [hempt] at he; exact Set.notMem_empty _ he
  obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL3_EDGE_FIRST (V := V) (ul := ul) hs hp hb he
  have h4 : vl.length = 4 := hbvl.1
  let v1 := vl.getD 2 0; let v2 := vl.getD 3 0
  have hvl_eq : vl = [u0, u1, v1, v2] := by
    have hl4 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0, vl.getD 3 0] := by
      rcases vl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp at h4 ⊢
    rw [hl4, ← hu0, ← hu1]
  have hXeq : mcell3 V ul = mcell3 V [u0, u1, v1, v2] := hcell.trans (by rw [hvl_eq])
  rw [hXeq]; rw [hvl_eq] at hbvl; rw [hXeq] at hnu he
  have hres := gammaX_gamma3f (V := V) (X := mcell3 V [u0, u1, v1, v2])
    (ul := [u0, u1, v1, v2]) (u0 := u0) (u1 := u1) (u2 := v1) (u3 := v2)
    (y4 := dist u1 v1) (y5 := dist u0 v1) (y6 := dist u0 u1)
    hs hp hbvl (BumpP4.MCELL3 V [u0, u1, v1, v2]) hnu rfl rfl rfl rfl
  have hcw := MCELL3_CRITICAL_WEIGHT V _ u0 u1 v1 v2 hnl hp hs hcey rfl he hbvl
  have hbb : betaBumpV1 V {u0, u1} (mcell3 V [u0, u1, v1, v2]) = 0 := by
    rw [BumpP4.MCELL3 V _]
    exact BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} 3 (by omega) hp hs hbvl
      (BumpP4.MCELL3 V _ ▸ hnu)
  have hdom := MCELL3_DOMAIN V [u0, u1, v1, v2] hs hp hbvl hnu
  have het : etaAtEdgeLengths (dist u0 u1) (dist u1 v1) (dist u0 v1) < Real.sqrt 2 :=
    (mi_eta_y_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2.symm ▸ hdom.2.2.2.2.2.2.2
  have hweight : wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1) =
      wtcount3Y (dist u0 u1) (dist u1 v1) (dist u0 v1) := by
    unfold wtcount3Y
    omega
  rw [hres.2.2.2.2.2.2.2, hres.2.2.2.2.1, hcw, hweight, hbb, add_zero,
    ← (mi_gamma3f_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2]
  simpa [mul_one_div, div_eq_mul_inv] using p25w6_cell3_008_aux (proj_cell3_bank hnl)
    (dist u0 u1) (dist u1 v1) (dist u0 v1) hcey.1 hdom.2.1 hdom.2.2.1 hcey.2
    hdom.2.2.2.2.1.le hdom.2.2.2.2.2.1.le het

private theorem p25w6_finR (V : Set V3) (u0 u1 : V3) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) :
    ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} : Set (Set V3)).Finite :=
  (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl).subset fun _ h => ⟨h.1, h.2.1⟩

theorem real_model_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f)
    (hno4 : ¬ cc4 V u0 u1 f i) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => 0.008 * dihX V X (u0, u1)) ≤
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
  have hfinR := p25w6_finR V u0 u1 f i hp hs
  simp only [setSum, hfinR, ↓reduceDIte]
  refine Finset.sum_le_sum fun X hX => ?_
  obtain ⟨hm, he, hsub, -, -⟩ := hfinR.mem_toFinset.mp hX
  have hnn : ¬ nullSet X := fun hnull => by
    obtain ⟨k, ul, rfl, -⟩ := hm
    exact absurd (BumpP4.RIJRIED V ul k hnull ▸ he) (Set.notMem_empty _)
  obtain ⟨k, v1, v2, hb, hk, hXeq⟩ :=
    EDGE_IMP_K23 V X u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr hm he hsub
  rcases hk with rfl | rfl
  · have hX2 : X = mcell2 V [u0, u1, v1, v2] := hXeq.trans (BumpP4.MCELL2 V _)
    have hcw := MCELL2_CRITICAL_WEIGHT1 V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey hX2 he hb
    have h008 := (CC_2_PROPS V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey hX2 he hb).2.2.2
    have hbb : betaBumpV1 V {u0, u1} X = 0 :=
      hXeq.symm ▸ BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} 2 (by omega) hp hs hb
        (hXeq ▸ hnn)
    rw [hcw, hbb, add_zero, mul_one]; exact h008.le
  · rw [hXeq] at he ⊢
    exact MCELL3_008 V (mcell 3 V [u0, u1, v1, v2]) u0 u1 [u0, u1, v1, v2] hnl hp hs
      (BumpP4.MCELL3 V _).symm hcey he hb

theorem real_model_cell23 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i →
      gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) +
          gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) ≤
        ggMcell V f u0 u1 i := by
  intro i hno4
  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hgg := CC_3_SUM_fn V u0 u1 w0 n f i
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  have hfinR := p25w6_finR V u0 u1 f i hp hs
  have hRnn : 0 ≤ setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
    simp only [setSum, hfinR, ↓reduceDIte]
    refine Finset.sum_nonneg fun X hX => ?_
    obtain ⟨⟨k, ul, hXeq, hb⟩, he, hsub, -, -⟩ := hfinR.mem_toFinset.mp hX
    have hnn : ¬ nullSet X := fun hnull =>
      absurd (BumpP4.RIJRIED V ul k (hXeq ▸ hnull) ▸ (hXeq ▸ he)) (Set.notMem_empty _)
    have hcrit := (critical_edgeX_critical_edge_y V X u0 u1).2 ⟨he, hcey⟩
    rcases (by omega : k ≤ 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with hk1 | rfl | rfl | hk4
    · exact absurd (BumpP4.EDGE_IMP_K2 V ul k hs hp hb hk1 ▸ (hXeq ▸ he)) (Set.notMem_empty _)
    · exact GAMMAX_NO_BETA V ul X {u0, u1} 2 hp hs hb hXeq hnn (by omega) hcrit
        (TSKAJXY_2 V X ul hnl hs hp hb (hXeq.trans (BumpP4.MCELL2 V ul)))
    · exact GAMMAX_NO_BETA V ul X {u0, u1} 3 hp hs hb hXeq hnn (by omega) hcrit
        (TSKAJXY034W2.p21h_cell3_branch (V := V) (X := X) hs hp (cell3_from_ineq_thm hnl.1) hb rfl
          hXeq)
    · have hX4 : X = mcell4 V ul := hXeq.trans ((MCELL_EXPLICIT k V ul).2.2.2.2 hk4)
      exact absurd ⟨ul, hb, hX4 ▸ he, hX4 ▸ hsub⟩ hno4
  rw [ggMcell, hgg, hbbA, hbbB]; simp only [add_zero]; linarith

theorem real_model_cell23_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i →
      (gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * azimMcell V f u0 u1 i ≤
        ggMcell V f u0 u1 i := by
  intro i hno4
  have haz := CC_3_SUM_fn V u0 u1 w0 n f i (fun X => dihX V X (u0, u1))
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  have hgg := CC_3_SUM_fn V u0 u1 w0 n f i
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have h008 := real_model_008 V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4
  set R : Set (Set V3) := {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
  have hfinR : R.Finite := p25w6_finR V u0 u1 f i hp hs
  have hlin : setSum R (fun X => 0.008 * dihX V X (u0, u1)) =
      0.008 * setSum R (fun X => dihX V X (u0, u1)) := by
    simp only [setSum, hfinR, ↓reduceDIte]
    exact (Finset.mul_sum hfinR.toFinset (fun X => dihX V X (u0, u1)) 0.008).symm
  rw [azimMcell, ggMcell, haz, hgg, hbbA, hbbB]
  simp only [add_zero] at h008 ⊢; linarith

theorem GAMMAX_008a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f)
    (hno4 : ¬ cc4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1) ≤
      gammaX V (ccCell V [u0, u1, f i]) lmfun * criticalWeight V (ccCell V [u0, u1, f i]) := by
  obtain ⟨hk3a, hbarA, -, hbbA, -, -, -, -, -, -, -, -, -, -, hleafA, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  obtain ⟨e0, e1, -⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1; rw [e0, e1] at hstem
  have hX : ccCell V [u0, u1, f i] = mcell3 V (ccUh V [u0, u1, f i]) := by
    unfold ccCell; rw [hk3a]; exact (BumpP4.MCELL3 V _).symm
  simpa [hbbA] using MCELL3_008 V _ u0 u1 (ccUh V [u0, u1, f i]) hnl hp hs hX hcey hstem hbarA

theorem GAMMAX_008b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f)
    (hno4 : ¬ cc4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) ≤
      gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  obtain ⟨-, -, hbarB, -, hbbB, hk3b, -, -, -, -, -, -, -, -, -, -, hleafB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
  obtain ⟨e0B, e1B, -⟩ := EL_CC_UH (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0B e1B
  rw [e0B, e1B, Set.pair_comm] at hstem
  have hX : ccCell V [u1, u0, f (i + 1)] = mcell3 V (ccUh V [u1, u0, f (i + 1)]) := by
    unfold ccCell; rw [hk3b]; exact (BumpP4.MCELL3 V _).symm
  simpa [hbbB] using MCELL3_008 V _ u0 u1 (ccUh V [u1, u0, f (i + 1)]) hnl hp hs hX hcey hstem hbarB

theorem real_model_3a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i]) := by
  intro i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, hd02, -, hd14, -,
    hu01, hu02, -, hu14, -, hetA, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V _)
  rw [mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 _ _ _ hd01 hd02 hd14 hu01 hu02 hu14 hetA

theorem real_model_3b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  intro i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, -, hd02, -, hd12,
    hu01, -, hu02, -, hu12, -, hetB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V _)
  rw [mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 _ _ _ hd01 hd02 hd12 hu01 hu02 hu12 hetB

theorem real_model_gr (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i →
      0.008 * azimMcell V f u0 u1 i ≤ ggMcell V f u0 u1 i := fun i hno4 => by
  linarith [real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i hno4,
    GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4,
    GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4]

theorem JSP_BOUNDS (u0 u1 u2 : V3) (hnl : packNonlinearNonOx3q1h)
    (hnc : ¬ Collinear3 u0 u1 u2) (hhl : hl [u0, u1, u2] ≤ 1.34)
    (h1 : 2 * hminus ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) (h3 : 2 ≤ dist u1 u2) :
    dist u0 u2 < 2 * hminus ∧ dist u1 u2 < 2 * hminus := by
  refine ⟨?_, JSPEVYT_EXPLICIT u0 u1 u2 hnl hnc hhl h1 h2⟩
  have hnc' : ¬ Collinear3 u1 u0 u2 := fun h => hnc <| by
    have hset : ({u1, u0, u2} : Set V3) = {u0, u1, u2} := by ext z; simp; tauto
    change Collinear ℝ ({u0, u1, u2} : Set V3); rw [← hset]; exact h
  have hhl' : hl [u1, u0, u2] ≤ 1.34 := by
    have hset : ([u1, u0, u2].toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by
      ext x; simp; tauto
    change radV ([u1, u0, u2].toFinset : Set V3) ≤ 1.34
    rw [hset]; exact hhl
  exact JSPEVYT_EXPLICIT u1 u0 u2 hnl hnc' hhl' (dist_comm u0 u1 ▸ h1) h3

private theorem p25w7_rad2Y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  change rad2X (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
    rad2X (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5)
  unfold rad2X; rw [p25w4_deltaX_sym23, show rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
    (y6 * y6) =
    rhoX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) by unfold rhoX; ring]

private theorem p25w7_gamma23Keep135X_yOfX_eq (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : criticalEdgeY y1) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) :
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6 =
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
        (dihY y1 y2 y3 y4 y5 y6 - dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)) * 0.008
          := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  change gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5) +
      (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2) * 0.008 = _
  rw [mi_gamma3_x_gamma3f 0 0 0 y1 y3 y5 hy1.1 hb3 hb3' hb5 hb5']
  unfold dihY; rw [hs2]

/-- Unified PEMKWU spine-5 inequality core for both `real_model_pema` and `real_model_pemb`. -/
private theorem p25w7_pem_core (u0 u1 vKeep vOther : V3) (y4 az gg gx cw dx : ℝ)
    (hnl : packNonlinearNonOx3q1h) (hcey : criticalEdgeY (dist u0 u1))
    (hcolK : ¬ Collinear3 u0 u1 vKeep) (hcolO : ¬ Collinear3 u0 u1 vOther)
    (hltK : hl [u0, u1, vKeep] < 1.34) (hnltO : ¬ (hl [u0, u1, vOther] < 1.34))
    (hazlt : az < 1.074)
    (hd0K : 2 ≤ dist u0 vKeep) (hd1K : 2 ≤ dist u1 vKeep)
    (hd0O : 2 ≤ dist u0 vOther) (hd1O : 2 ≤ dist u1 vOther)
    (hu0O : dist u0 vOther ≤ 2 * Real.sqrt 2) (hu1O : dist u1 vOther ≤ 2 * Real.sqrt 2)
    (hetO : etaAtEdgeLengths (dist u0 u1) (dist u0 vOther) (dist u1 vOther) < Real.sqrt 2)
    (hy4lo : 2 ≤ y4) (hy4hi : y4 ≤ 2 * Real.sqrt 2)
    (hdyle : dihY (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4 (dist u1 vKeep) (dist u1 vOther)
      ≤ az)
    (hy4rad2 : 2 ≤ rad2YP25 (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4 (dist u1 vKeep) (dist
      u1 vOther))
    (hgK : gx = gamma3f (dist u0 u1) (dist u0 vKeep) (dist u1 vKeep) (Real.sqrt 2) lmfun)
    (hcwK : cw = 1)
    (hdK : dihY (dist u0 u1) (Real.sqrt 2) (dist u0 vKeep) (Real.sqrt 2) (dist u1 vKeep) (Real.sqrt
      2) = dx)
    (hfinal : (gx * cw - 0.008 * dx) + 0.008 * az ≤ gg) :
    spine5CoefficientA + spine5CoefficientB * az ≤ gg := by
  have hjK := JSP_BOUNDS u0 u1 vKeep hnl hcolK hltK.le hcey.1 hd0K hd1K
  have hbneg : spine5CoefficientB ≤ 0 := by unfold spine5CoefficientB; norm_num
  have hbank := proj_bank_PEMKWU hnl (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4
    (dist u1 vKeep) (dist u1 vOther) hcey.1 hcey.2 hd0O (mi_sqrt8_eq.symm ▸ hu0O)
    hd0K hjK.1.le hy4lo (mi_sqrt8_eq.symm ▸ hy4hi) hd1K hjK.2.le hd1O (mi_sqrt8_eq.symm ▸ hu1O)
  rw [p25w7_gamma23Keep135X_yOfX_eq _ _ _ _ _ _ hcey hd0K hjK.1.le hd1K hjK.2.le] at hbank
  have hetO2 : etaAtEdgeLengths (dist u0 u1) (dist u0 vOther) (dist u1 vOther) ^ 2 < 2 := by
    nlinarith [hetO, ETA_Y_POS_LE_ALT u0 u1 vOther, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg 2]
  have hetK134 := ETA_Y_LEMMA_ALT u0 u1 vKeep 1.34 hcolK hltK.le
  have hlt134O := ETA_Y_LEMMA u0 u1 vOther 1.34 hcolO (by norm_num) (not_lt.mp hnltO)
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
  · rw [hdK, ← hgK] at h1
    have hmul := mul_le_mul_of_nonpos_left hdyle hbneg
    rw [hcwK, mul_one] at hfinal
    change aSpine5 + bSpine5 * az ≤ gg
    have hmul' : bSpine5 * az ≤ bSpine5 * _ := hmul
    linarith
  · have h2' : rad2YP25 (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4 (dist u1 vKeep) (dist u1
    vOther) < 2 := h2
    linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem real_model_pema (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ ¬ (hl [u0, u1, f (i + 1)] < 1.34) ∧
        azimMcell V f u0 u1 i < 1.074 →
      spine5CoefficientA + spine5CoefficientB * azimMcell V f u0 u1 i ≤ ggMcell V f u0 u1 i := by
  rintro i ⟨hno4, hltA, hnltB, hazlt⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, -, hd02,
    hd03, hd12, hd13, -, -, hu03, -, hu13, -, hetB, -, -, hazm,
    ⟨y4, hy4lo, hy4hi, -, hy4dih, hy4rad2, -⟩⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA hltA.le hcey.1 hd02 hd12
  refine p25w7_pem_core u0 u1 (f i) (f (i + 1)) y4 (azimMcell V f u0 u1 i)
    (ggMcell V f u0 u1 i) (gammaX V (ccCell V [u0, u1, f i]) lmfun)
    (criticalWeight V (ccCell V [u0, u1, f i])) (dihX V (ccCell V [u0, u1, f i]) (u0, u1))
    hnl hcey hcolA hcolB hltA hnltB hazlt hd02 hd12 hd03 hd13 hu03 hu13 hetB hy4lo hy4hi
    (by rw [hazm, ← p25w4_dihY_sym23]; exact hy4dih) (p25w7_rad2Y_sym23 _ _ _ _ _ _ ▸ hy4rad2)
    (mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4)
    (critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 hjA)
    (by rw [mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]; exact
      (p25w4_dihY_sym23 _ _ _ _ _ _).symm)
    (by
      have hcell := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr
        i hno4
      linarith [hcell, GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4])

theorem real_model_pemb (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i ∧
        ¬ (hl [u0, u1, f i] < 1.34) ∧ hl [u0, u1, f (i + 1)] < 1.34 ∧
        azimMcell V f u0 u1 i < 1.074 →
      spine5CoefficientA + spine5CoefficientB * azimMcell V f u0 u1 i ≤ ggMcell V f u0 u1 i := by
  rintro i ⟨hno4, hnltA, hltB, hazlt⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, -, hd02,
    hd03, hd12, hd13, -, hu02, -, hu12, -, hetA, -, -, -, hazm,
    ⟨y4, hy4lo, hy4hi, -, hy4dih, hy4rad2, -⟩⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB hltB.le hcey.1 hd03 hd13
  refine p25w7_pem_core u0 u1 (f (i + 1)) (f i) y4 (azimMcell V f u0 u1 i)
    (ggMcell V f u0 u1 i) (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun)
    (criticalWeight V (ccCell V [u1, u0, f (i + 1)])) (dihX V (ccCell V [u1, u0, f (i + 1)]) (u0,
      u1))
    hnl hcey hcolB hcolA hltB hnltA hazlt hd03 hd13 hd02 hd12 hu02 hu12 hetA hy4lo hy4hi
    (hazm.symm ▸ hy4dih) hy4rad2
    (mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4)
    (critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 hjB)
    (by rw [mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]; exact
      (p25w4_dihY_sym23 _ _ _ _ _ _).symm)
    (by
      have hcell := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr
        i hno4
      linarith [hcell, GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4])

end Kepler.Text
end
