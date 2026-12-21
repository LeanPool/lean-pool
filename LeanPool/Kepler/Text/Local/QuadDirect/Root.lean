/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.QuadDirect.QuadGeom
public import LeanPool.Kepler.Text.Local.QuadDirect.CertSound
public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic1A
public import LeanPool.Kepler.Text.Local.PentHexDirect.Analytic1B

/-!
# Root

Kepler.Text.Local.QuadDirect — Standalone Zero-Variational 3-gon & 4-gon `JEJTVGB` Pilot (B4b).

Proves ALL FOUR 3-gon and 4-gon contracts of `JEJTVGB_concl` (`LocalAuto1.lean:464-522`) directly
in True Standard Three (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero
`native_decide`)
with ZERO variational calculus and ZERO direct imports from `LocalAuto5..38`, `LA35/*`,
`LocalConcl/*`,
`Planarity*`, or `Conforming*`:
  1. `JEJTVGB_std3_concl_proved`       (`JEJTVGB_std3_concl`, `0 ≤ tau3`)
  2. `JEJTVGB_std4_concl_proved`       (`JEJTVGB_std_concl` specialized to `V.ncard = 4`, `0.206 ≤
  tauFun`)
  3. `JEJTVGB_quad_pro_concl_proved`   (`JEJTVGB_quad_pro_concl`, `0.477 ≤ tauFun`)
  4. `JEJTVGB_quad_diag_concl_proved`  (`JEJTVGB_quad_diag_concl`, `0.467 ≤ tauFun`)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open Kepler.Geom
open Kepler.Text
open Kepler.Text.Fan


/-! ## 1. Elementary Geometric Helpers -/

private theorem two_mul_h0_eq : (2 * h0 : ℝ) = 63 / 25 := by
  unfold h0; norm_num

private theorem sqrt8_bounds : (7071 / 2500 : ℝ) ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ 5657 / 2000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩

private theorem norm_bounds_of_ballAnnulus {V : Set V3} (hV : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V)
  :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 63 / 25 := by
  have hba := hV hv
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    not_lt] at hba
  rw [two_mul_h0_eq] at hba
  exact ⟨hba.2, hba.1⟩

private theorem ne_zero_of_norm_ge_two {v : V3} (h : (2 : ℝ) ≤ ‖v‖) : v ≠ 0 := by
  intro hv; rw [hv, norm_zero] at h; linarith

private theorem not_collinear3_of_std_edge {a b : V3}
    (ha : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) (hb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25)
    (hab : 2 ≤ dist a b ∧ dist a b ≤ 63 / 25) : ¬ Collinear3 0 a b := fun hcol => by
  obtain ⟨t, ht⟩ := (collinear3_iff_smul (ne_zero_of_norm_ge_two ha.1)).mp hcol
  have hbe : b = t • a := by simpa [sub_zero] using ht
  have hbn : ‖b‖ = |t| * ‖a‖ := by rw [hbe, norm_smul, Real.norm_eq_abs]
  have hd : dist a b = |1 - t| * ‖a‖ := by
    rw [dist_eq_norm, hbe, show a - t • a = (1 - t) • a by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
  rcases le_or_gt 0 t with ht0 | htneg
  · have hdiff : |1 - t| * ‖a‖ = |‖a‖ - ‖b‖| := by
      rw [hbn, abs_of_nonneg ht0, show ‖a‖ - t * ‖a‖ = (1 - t) * ‖a‖ by ring, abs_mul, abs_of_nonneg
        (norm_nonneg a)]
    rw [hdiff] at hd; rcases le_or_gt ‖a‖ ‖b‖ with hle | hlt
    · rw [abs_of_nonpos (by linarith)] at hd; linarith
    · rw [abs_of_pos (by linarith)] at hd; linarith
  · rw [abs_of_neg htneg] at hbn; rw [abs_of_pos (by linarith : 0 < 1 - t)] at hd; nlinarith

private theorem lagrangeF56_V3_eq {a b c : V3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ¬ Collinear3 0 a b) (hbc : ¬ Collinear3 0 b c) (hca : ¬ Collinear3 0 c a) :
    (1 / 2 : ℝ) * tau3 a b c +
      (33 / 200 : ℝ) * (dihV 0 a b c - dihV 0 b c a - dihV 0 c a b) +
      (-11 / 100 : ℝ) * (2 * ‖a‖ - ‖b‖ - ‖c‖) =
    Kepler.Text.Local.PentHexDirect.lagrangeF56 ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have hba : ¬ Collinear3 0 b a := fun h => hab (by simpa [Collinear3, Set.pair_comm] using h)
  have hcb : ¬ Collinear3 0 c b := fun h => hbc (by simpa [Collinear3, Set.pair_comm] using h)
  have hac : ¬ Collinear3 0 a c := fun h => hca (by simpa [Collinear3, Set.pair_comm] using h)
  unfold Kepler.Text.Local.PentHexDirect.lagrangeF56 Kepler.Text.Local.PentHexDirect.lagrangeFGen5
  rw [tau3_eq_taum ha hb hc hab hbc hca,
      dihV_eq_dihY ha hab hac, dihV_eq_dihY hb hbc hba, dihV_eq_dihY hc hca hcb,
      dist_comm c a, dist_comm c b, dist_comm b a]

private theorem not_collinear3_diags {a b c d : V3}
    (ha : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) (hb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25)
    (hc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25) (hd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25)
    (hab : dist a b ≤ Real.sqrt 8) (hbc : dist b c ≤ 63 / 25)
    (hcd : dist c d ≤ 63 / 25) (_hda : dist d a ≤ 63 / 25)
    (hac : 63 / 25 ≤ dist a c) (hbd : 63 / 25 ≤ dist b d) :
    ¬ Collinear3 0 a c ∧ ¬ Collinear3 0 b d ∧ ¬ Collinear3 0 c a ∧ ¬ Collinear3 0 d b :=
  have hc_ac := not_collinear3_of_quad_edges ha.1 hb.1 hc.1 (two_mul_h0_eq ▸ ha.2) (two_mul_h0_eq ▸
    hc.2)
    hab (two_mul_h0_eq ▸ hbc) (two_mul_h0_eq ▸ hac)
  have hc_bd := not_collinear3_of_quad_edges hb.1 hc.1 hd.1 (two_mul_h0_eq ▸ hb.2) (two_mul_h0_eq ▸
    hd.2)
    (le_trans hbc (by linarith [sqrt8_bounds.1, show (63 / 25 : ℝ) ≤ 7071 / 2500 by norm_num]))
    (two_mul_h0_eq ▸ hcd) (two_mul_h0_eq ▸ hbd)
  ⟨hc_ac, hc_bd, fun h => hc_ac (by simpa [Collinear3, Set.pair_comm] using h),
    fun h => hc_bd (by simpa [Collinear3, Set.pair_comm] using h)⟩

private theorem std4_cut_bound {a b c d : V3}
    (ha : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) (hb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25)
    (hc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25) (hd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25)
    (hab : 2 ≤ dist a b ∧ dist a b ≤ 63 / 25) (hbc : 2 ≤ dist b c ∧ dist b c ≤ 63 / 25)
    (hcd : 2 ≤ dist c d ∧ dist c d ≤ 63 / 25) (hda : 2 ≤ dist d a ∧ dist d a ≤ 63 / 25)
    (hac : 63 / 25 ≤ dist a c ∧ dist a c ≤ 301 / 100)
    (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : c ≠ 0) (h4 : d ≠ 0)
    (h_ab : ¬ Collinear3 0 a b) (h_bc : ¬ Collinear3 0 b c)
    (h_cd : ¬ Collinear3 0 c d) (h_da : ¬ Collinear3 0 d a)
    (h_ac : ¬ Collinear3 0 a c) (h_ca : ¬ Collinear3 0 c a) :
    (0.206 : ℝ) ≤ tau3 b c a + tau3 d a c := by
  rw [tau3_eq_taum h2 h3 h1 h_bc h_ca h_ab, tau3_eq_taum h4 h1 h3 h_da h_ac h_cd]
  have ht1 := Kepler.Text.Local.PentHexDirect.ph_1AEar_ge (y4 := dist c a) (y5 := dist b a) (y6 :=
    dist b c) hb hc ha
    (by rw [dist_comm]; exact hac) (by rw [dist_comm]; exact hab) hbc
  have ht2 := Kepler.Text.Local.PentHexDirect.ph_1AEar_ge (y4 := dist a c) (y5 := dist d c) (y6 :=
    dist d a) hd ha hc hac
    (by rw [dist_comm]; exact hcd) hda
  norm_num at *; linarith

/-! ## 2. Theorem 1: `JEJTVGB_std3_concl` (3-gon) -/

/-- Direct proof of `JEJTVGB_std3_concl` (`LocalAuto1.lean:473`). -/
theorem JEJTVGB_std3_concl_proved : JEJTVGB_std3_concl := by
  intro v1 v2 v3 h1l h2l h3l h1h h2h h3h h12l h13l h23l h12h h13h h23h
  rw [two_mul_h0_eq] at h1h h2h h3h h12h h13h h23h
  have hv1 : v1 ≠ 0 := ne_zero_of_norm_ge_two h1l
  have hv2 : v2 ≠ 0 := ne_zero_of_norm_ge_two h2l
  have hv3 : v3 ≠ 0 := ne_zero_of_norm_ge_two h3l
  have h12 := not_collinear3_of_std_edge ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h12l, h12h⟩
  have h23 := not_collinear3_of_std_edge ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h23l, h23h⟩
  have h31 : ¬ Collinear3 0 v3 v1 := fun h =>
    not_collinear3_of_std_edge ⟨h1l, h1h⟩ ⟨h3l, h3h⟩ ⟨h13l, h13h⟩ (by simpa [Collinear3,
      Set.pair_comm] using h)
  rw [tau3_eq_taum hv1 hv2 hv3 h12 h23 h31]
  exact taum_nonneg_std3 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h23l, h23h⟩ ⟨h13l, h13h⟩ ⟨h12l, h12h⟩

/-! ## 3. Core 4-gon Theorem for `quad_diag` (`d02, d13 ≥ 3`) -/

private theorem quad_diag_core {v0 v1 v2 v3 : V3}
    (hn0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 63 / 25) (hn1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 63 / 25)
    (hn2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 63 / 25) (hn3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 63 / 25)
    (he01 : 2 ≤ dist v0 v1 ∧ dist v0 v1 ≤ 63 / 25) (he12 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 63 / 25)
    (he23 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 63 / 25) (he30 : 2 ≤ dist v3 v0 ∧ dist v3 v0 ≤ 63 / 25)
    (hd02 : 3 ≤ dist v0 v2) (hd13 : 3 ≤ dist v1 v3)
    (h01 : ¬ Collinear3 0 v0 v1) (h12 : ¬ Collinear3 0 v1 v2)
    (h23 : ¬ Collinear3 0 v2 v3) (h30 : ¬ Collinear3 0 v3 v0)
    (hc0 : azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3)
    (hc1 : azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈ wedgeGe 0 v1 v2 v0)
    (hc2 : azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1)
    (hc3 : azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈ wedgeGe 0 v3 v0 v2) :
    (0.467 : ℝ) ≤ rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) := by
  have hv0 := ne_zero_of_norm_ge_two hn0.1; have hv1 := ne_zero_of_norm_ge_two hn1.1
  have hv2 := ne_zero_of_norm_ge_two hn2.1; have hv3 := ne_zero_of_norm_ge_two hn3.1
  obtain ⟨h02, h13, h20, h31⟩ := not_collinear3_diags hn0 hn1 hn2 hn3
    (by linarith [he01.2, sqrt8_bounds.1]) he12.2 he23.2 he30.2 (by linarith) (by linarith)
  have hsplit := (quad_splits_and_lagrange hv0 hv1 hv2 hv3 h01 h12 h23 h30 h02 h13 hc0 hc1 hc2
    hc3).2.2 (33 / 200) (-11 / 100)
  dsimp only at hsplit
  rw [hsplit, lagrangeF56_V3_eq hv1 hv2 hv0 h12 h20 h01, lagrangeF56_V3_eq hv3 hv0 hv2 h30 h02 h23,
      lagrangeF56_V3_eq hv2 hv3 hv1 h23 h31 h12, lagrangeF56_V3_eq hv0 hv1 hv3 h01 h13 h30]
  have hf1 := Kepler.Text.Local.PentHexDirect.ph_1BQStd_ge hn1 hn2 hn0 (by rw [dist_comm]; exact
    hd02) (by rw [dist_comm]; exact he01) he12 (deltaY_nonneg_of_V3 v1 v2 v0 hv1)
  have hf2 := Kepler.Text.Local.PentHexDirect.ph_1BQStd_ge hn3 hn0 hn2 hd02
    (by simpa only [dist_comm] using he23) he30 (deltaY_nonneg_of_V3 v3 v0 v2 hv3)
  have hf3 := Kepler.Text.Local.PentHexDirect.ph_1BQStd_ge hn2 hn3 hn1 (by rw [dist_comm]; exact
    hd13) (by rw [dist_comm]; exact he12) he23 (deltaY_nonneg_of_V3 v2 v3 v1 hv2)
  have hf4 := Kepler.Text.Local.PentHexDirect.ph_1BQStd_ge hn0 hn1 hn3 hd13
    (by simpa only [dist_comm] using he30) he01 (deltaY_nonneg_of_V3 v0 v1 v3 hv0)
  norm_num at *; linarith

private theorem card4_setup {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hV : V ⊆ ballAnnulus) (hcard : V.ncard = 4) :
    ∃ v0 v1 v2 v3 : V3, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧ V = {v0, v1, v2,
      v3} ∧
      ({v0, v1} ∈ E ∧ {v1, v2} ∈ E ∧ {v2, v3} ∈ E ∧ {v3, v0} ∈ E) ∧ ({v0, v2} ∉ E ∧ {v1, v3} ∉ E) ∧
      (¬ Collinear3 0 v0 v1 ∧ ¬ Collinear3 0 v1 v2 ∧ ¬ Collinear3 0 v2 v3 ∧ ¬ Collinear3 0 v3 v0) ∧
      (2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 63 / 25) ∧ (2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 63 / 25) ∧
      (2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 63 / 25) ∧ (2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 63 / 25) ∧
      (azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3) ∧ (azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈
        wedgeGe 0 v1 v2 v0) ∧
      (azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1) ∧ (azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈
        wedgeGe 0 v3 v0 v2) ∧
      tauFun V E FF = rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
        rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) := by
  obtain ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, hVeq, he, hne, hnc, hc0, hc1, hc2, hc3,
    htau⟩ :=
    convexLocalFan_card4_extract hclf hcard
  have hb : ∀ u ∈ ({v0, v1, v2, v3} : Set V3), 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 63 / 25 := fun u hu =>
    norm_bounds_of_ballAnnulus hV (hVeq ▸ hu)
  exact ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, hVeq, he, hne, hnc,
    hb v0 (by simp), hb v1 (by simp), hb v2 (by simp), hb v3 (by simp), hc0, hc1, hc2, hc3, htau⟩

/-- Direct proof of `JEJTVGB_quad_diag_concl` (`LocalAuto1.lean:515`). -/
theorem JEJTVGB_quad_diag_concl_proved : JEJTVGB_quad_diag_concl := by
  intro V E FF hclf _hpack hV hcard hnonedge hedge
  obtain ⟨v0, v1, v2, v3, _, hne02, hne03, _, hne13, _, hVeq, ⟨he01, he12, he23, he30⟩,
    ⟨hne_e02, hne_e13⟩, ⟨h01, h12, h23, h30⟩, hn0, hn1, hn2, hn3, hc0, hc1, hc2, hc3, htau⟩ :=
      card4_setup hclf hV hcard
  have he (u w : V3) (h : {u, w} ∈ E) : 2 ≤ dist u w ∧ dist u w ≤ 63 / 25 := by
    have hbound := hedge u w h
    rwa [two_mul_h0_eq] at hbound
  rw [htau]
  exact quad_diag_core hn0 hn1 hn2 hn3 (he _ _ he01) (he _ _ he12) (he _ _ he23) (he _ _ he30)
    (hnonedge v0 v2 hne02 (hVeq ▸ by simp) (hVeq ▸ by simp) hne_e02)
    (hnonedge v1 v3 hne13 (hVeq ▸ by simp) (hVeq ▸ by simp) hne_e13) h01 h12 h23 h30 hc0 hc1 hc2 hc3

/-- Direct proof of the 4-gon specialization of `JEJTVGB_std_concl` (`LocalAuto1.lean:464`). -/
theorem JEJTVGB_std4_concl_proved :
    ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
      ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus → V.ncard = 4 →
      (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
      (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) → dTame V.ncard ≤ tauFun V E FF :=
        by
  intro V E FF hclf _hpack hV hcard hnonedge hedge
  rw [hcard, show dTame 4 = 0.206 by norm_num [dTame]]
  obtain ⟨v0, v1, v2, v3, _, hne02, hne03, _, hne13, _, hVeq, ⟨he01, he12, he23, he30⟩,
    ⟨hne_e02, hne_e13⟩, ⟨h01, h12, h23, h30⟩, hn0, hn1, hn2, hn3, hc0, hc1, hc2, hc3, htau⟩ :=
      card4_setup hclf hV hcard
  have he (u w : V3) (h : {u, w} ∈ E) : 2 ≤ dist u w ∧ dist u w ≤ 63 / 25 := by
    have hbound := hedge u w h
    rwa [two_mul_h0_eq] at hbound
  have hd02 := hnonedge v0 v2 hne02 (hVeq ▸ by simp) (hVeq ▸ by simp) hne_e02
  have hd13 := hnonedge v1 v3 hne13 (hVeq ▸ by simp) (hVeq ▸ by simp) hne_e13
  rw [two_mul_h0_eq] at hd02 hd13; rw [htau]
  by_cases hboth : 3 ≤ dist v0 v2 ∧ 3 ≤ dist v1 v3
  · have h := quad_diag_core hn0 hn1 hn2 hn3 (he _ _ he01) (he _ _ he12) (he _ _ he23)
      (he _ _ he30) hboth.1 hboth.2 h01 h12 h23 h30 hc0 hc1 hc2 hc3
    linarith
  · have hv0 := ne_zero_of_norm_ge_two hn0.1; have hv1 := ne_zero_of_norm_ge_two hn1.1
    have hv2 := ne_zero_of_norm_ge_two hn2.1; have hv3 := ne_zero_of_norm_ge_two hn3.1
    obtain ⟨h02, h13, h20, h31⟩ := not_collinear3_diags hn0 hn1 hn2 hn3
      (by linarith [(he _ _ he01).2, sqrt8_bounds.1]) (he _ _ he12).2 (he _ _ he23).2 (he _ _
        he30).2 hd02 hd13
    have hsp := quad_splits_and_lagrange hv0 hv1 hv2 hv3 h01 h12 h23 h30 h02 h13 hc0 hc1 hc2 hc3
    rcases le_or_gt (dist v0 v2) 3 with h02_le | h02_gt
    · rw [hsp.1]; exact std4_cut_bound hn0 hn1 hn2 hn3 (he _ _ he01) (he _ _ he12) (he _ _ he23) (he
      _ _ he30) ⟨hd02, by linarith⟩ hv0 hv1 hv2 hv3 h01 h12 h23 h30 h02 h20
    · have h13_le : dist v1 v3 ≤ 3 := by by_contra hgt; push Not at hgt; exact hboth ⟨h02_gt.le,
      hgt.le⟩
      rw [hsp.2.1]; exact std4_cut_bound hn1 hn2 hn3 hn0 (he _ _ he12) (he _ _ he23) (he _ _ he30)
        (he _ _ he01) ⟨hd13, by linarith⟩ hv1 hv2 hv3 hv0 h12 h23 h30 h01 h13 h31

/-! ## 6. Theorem 4: `JEJTVGB_quad_pro_concl` (`0.477`) -/

private theorem quad_pro_core {v0 v1 v2 v3 : V3}
    (hn0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 63 / 25) (hn1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 63 / 25)
    (hn2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 63 / 25) (hn3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 63 / 25)
    (he01 : 63 / 25 ≤ dist v0 v1 ∧ dist v0 v1 ≤ Real.sqrt 8)
    (he12 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 63 / 25) (he23 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 63 / 25)
    (he30 : 2 ≤ dist v3 v0 ∧ dist v3 v0 ≤ 63 / 25)
    (hd02 : Real.sqrt 8 ≤ dist v0 v2) (hd13 : Real.sqrt 8 ≤ dist v1 v3)
    (h01 : ¬ Collinear3 0 v0 v1) (h12 : ¬ Collinear3 0 v1 v2)
    (h23 : ¬ Collinear3 0 v2 v3) (h30 : ¬ Collinear3 0 v3 v0)
    (hc0 : azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3)
    (hc1 : azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈ wedgeGe 0 v1 v2 v0)
    (hc2 : azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1)
    (hc3 : azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈ wedgeGe 0 v3 v0 v2) :
    (0.477 : ℝ) ≤ rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) := by
  have hv0 := ne_zero_of_norm_ge_two hn0.1; have hv1 := ne_zero_of_norm_ge_two hn1.1
  have hv2 := ne_zero_of_norm_ge_two hn2.1; have hv3 := ne_zero_of_norm_ge_two hn3.1
  have hsq8 := sqrt8_bounds
  have he01_hi : dist v0 v1 ≤ 5657 / 2000 := le_trans he01.2 hsq8.2
  have hd02_lo : 7071 / 2500 ≤ dist v0 v2 := le_trans hsq8.1 hd02
  have hd13_lo : 7071 / 2500 ≤ dist v1 v3 := le_trans hsq8.1 hd13
  have h02 : ¬ Collinear3 0 v0 v2 := not_collinear3_of_quad_edges hn0.1 hn1.1 hn2.1
    (by rw [two_mul_h0_eq]; exact hn0.2) (by rw [two_mul_h0_eq]; exact hn2.2) he01.2
    (by rw [two_mul_h0_eq]; exact he12.2) (by rw [two_mul_h0_eq]; linarith)
  have h13 : ¬ Collinear3 0 v1 v3 := not_collinear3_of_quad_edges hn1.1 hn0.1 hn3.1
    (by rw [two_mul_h0_eq]; exact hn1.2) (by rw [two_mul_h0_eq]; exact hn3.2)
    (by rw [dist_comm]; exact he01.2) (by rw [dist_comm, two_mul_h0_eq]; exact he30.2)
    (by rw [two_mul_h0_eq]; linarith)
  have h20 : ¬ Collinear3 0 v2 v0 := fun h => h02 (by simpa [Collinear3, Set.pair_comm] using h)
  have h31 : ¬ Collinear3 0 v3 v1 := fun h => h13 (by simpa [Collinear3, Set.pair_comm] using h)
  have hsp := quad_splits_and_lagrange hv0 hv1 hv2 hv3 h01 h12 h23 h30 h02 h13 hc0 hc1 hc2 hc3
  by_cases hboth : 301 / 100 ≤ dist v0 v2 ∧ 301 / 100 ≤ dist v1 v3
  · have hlag := hsp.2.2 (33 / 200) (-11 / 100); dsimp only at hlag
    rw [hlag, lagrangeF56_V3_eq hv1 hv2 hv0 h12 h20 h01, lagrangeF56_V3_eq hv3 hv0 hv2 h30 h02 h23,
        lagrangeF56_V3_eq hv2 hv3 hv1 h23 h31 h12, lagrangeF56_V3_eq hv0 hv1 hv3 h01 h13 h30]
    have hf1 : (267 / 2000 : ℝ) ≤ Kepler.Text.Local.PentHexDirect.lagrangeF56 ‖v1‖ ‖v2‖ ‖v0‖ (dist
      v2 v0) (dist v1 v0) (dist v1 v2) := by
      rw [← Kepler.Text.Local.PentHexDirect.lagrangeF56_swap23]
      exact Kepler.Text.Local.PentHexDirect.ph_1BQCut_ge hn1 hn0 hn2 (by rw [dist_comm]; exact
        hboth.1) ⟨he12.1, by linarith [he12.2]⟩ (by rw [dist_comm]; exact ⟨he01.1, by linarith⟩) (by
        simpa [dist_comm] using deltaY_nonneg_of_V3 v1 v0 v2 hv1)
    have hf2 := Kepler.Text.Local.PentHexDirect.ph_1BQStd_ge hn3 hn0 hn2 (by linarith [hboth.1]) (by
      rw [dist_comm]; exact he23) he30 (deltaY_nonneg_of_V3 v3 v0 v2 hv3)
    have hf3 := Kepler.Text.Local.PentHexDirect.ph_1BQStd_ge hn2 hn3 hn1
      (by rw [dist_comm]; linarith [hboth.2]) (by rw [dist_comm]; exact he12) he23
      (deltaY_nonneg_of_V3 v2 v3 v1 hv2)
    have hf4 := Kepler.Text.Local.PentHexDirect.ph_1BQCut_ge hn0 hn1 hn3 hboth.2
      (by rw [dist_comm]; exact ⟨he30.1, by linarith [he30.2]⟩) ⟨he01.1, by linarith⟩
      (deltaY_nonneg_of_V3 v0 v1 v3 hv0)
    norm_num at *; linarith
  · rcases le_or_gt (dist v0 v2) (301 / 100) with h02_le | h02_gt
    · rw [hsp.1, tau3_eq_taum hv1 hv2 hv0 h12 h20 h01, tau3_eq_taum hv3 hv0 hv2 h30 h02 h23]
      have hp := taum_ge_qpro_pro_lo (y4 := dist v2 v0) (y5 := dist v1 v2) (y6 := dist v1 v0) hn1
        hn0 hn2 (by rw [dist_comm]; exact ⟨hd02_lo, h02_le⟩) he12 (by rw [dist_comm]; exact ⟨he01.1,
        he01_hi⟩)
      rw [Kepler.Text.Local.PentHexDirect.taum_swap23_5] at hp
      have hs := taum_ge_qpro_std_lo (y4 := dist v0 v2) (y5 := dist v3 v2) (y6 := dist v3 v0) hn3
        hn0 hn2 ⟨hd02_lo, h02_le⟩ (by rw [dist_comm]; exact he23) he30
      rw [dist_comm v2 v0] at hp ⊢; norm_num at *; linarith
    · have h13_le : dist v1 v3 ≤ 301 / 100 := by
        by_contra hgt
        push Not at hgt
        exact hboth ⟨h02_gt.le, hgt.le⟩
      rw [hsp.2.1, tau3_eq_taum hv2 hv3 hv1 h23 h31 h12, tau3_eq_taum hv0 hv1 hv3 h01 h13 h30]
      have hp := taum_ge_qpro_pro_lo (y4 := dist v1 v3) (y5 := dist v0 v3) (y6 := dist v0 v1) hn0
        hn1 hn3 ⟨hd13_lo, h13_le⟩ (by rw [dist_comm]; exact he30) ⟨he01.1, he01_hi⟩
      have hs := taum_ge_qpro_std_lo (y4 := dist v3 v1) (y5 := dist v2 v1) (y6 := dist v2 v3) hn2
        hn3 hn1 (by rw [dist_comm]; exact ⟨hd13_lo, h13_le⟩) (by rw [dist_comm]; exact he12) he23
      rw [dist_comm v3 v1] at hs ⊢; norm_num at *; linarith

private theorem quad_pro_rot_case {vp wp a b c d : V3} {E : Set (Set V3)}
    (hna : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) (hnb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25)
    (hnc : 2 ≤ ‖c‖ ∧ ‖c‖ ≤ 63 / 25) (hnd : 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 63 / 25)
    (hbc_e : {b, c} ∈ E) (hcd_e : {c, d} ∈ E) (hda_e : {d, a} ∈ E)
    (hd_ac : Real.sqrt 8 ≤ dist a c) (hd_bd : Real.sqrt 8 ≤ dist b d)
    (hab : ¬ Collinear3 0 a b) (hbc : ¬ Collinear3 0 b c) (hcd : ¬ Collinear3 0 c d) (hda : ¬
      Collinear3 0 d a)
    (hc_a : azim 0 a b d ≤ Real.pi ∧ c ∈ wedgeGe 0 a b d) (hc_b : azim 0 b c a ≤ Real.pi ∧ d ∈
      wedgeGe 0 b c a)
    (hc_c : azim 0 c d b ≤ Real.pi ∧ a ∈ wedgeGe 0 c d b) (hc_d : azim 0 d a c ≤ Real.pi ∧ b ∈
      wedgeGe 0 d a c)
    (hac : a ≠ c) (had : a ≠ d) (hbc_ne : b ≠ c) (hbd : b ≠ d) (hne_pw : vp ≠ wp) (hp_eq : ({vp, wp}
      : Set V3) = {a, b})
    (hplo : 63 / 25 ≤ dist vp wp) (hphi : dist vp wp ≤ Real.sqrt 8)
    (hother : ∀ u w : V3, {u, w} ∈ E → ({u, w} : Set V3) ≠ {vp, wp} → 2 ≤ dist u w ∧ dist u w ≤ 2 *
      h0) :
    (0.477 : ℝ) ≤ rho ‖a‖ * azim 0 a b d + rho ‖b‖ * azim 0 b c a +
      rho ‖c‖ * azim 0 c d b + rho ‖d‖ * azim 0 d a c - 2 * (Real.pi + sol0) := by
  have hpair : dist a b = dist vp wp := by
    have ha : a ∈ ({vp, wp} : Set V3) := hp_eq ▸ Set.mem_insert a _
    have hwa : wp ∈ ({a, b} : Set V3) := hp_eq.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton wp)
    have hva : vp ∈ ({a, b} : Set V3) := hp_eq.symm ▸ Set.mem_insert vp _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hwa hva
    rcases ha with rfl | rfl <;> [rcases hwa with hwa | rfl; rcases hva with hva | rfl]
    · exact absurd hwa.symm hne_pw
    · rfl
    · exact absurd hva hne_pw
    · exact dist_comm _ _
  have pne : ∀ {u w : V3}, (u ≠ a ∧ u ≠ b) ∨ (w ≠ a ∧ w ≠ b) → ({u, w} : Set V3) ≠ {vp, wp} := fun
    {u w} h heq => by
    rw [hp_eq] at heq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hm : u ∈ ({a, b} : Set V3) := heq ▸ Set.mem_insert u {w}
      simp [h1, h2] at hm
    · have hm : w ∈ ({a, b} : Set V3) :=
        heq ▸ Set.mem_insert_of_mem u (Set.mem_singleton w)
      simp [h1, h2] at hm
  have h12e := hother b c hbc_e (pne (Or.inr ⟨hac.symm, hbc_ne.symm⟩))
  have h23e := hother c d hcd_e (pne (Or.inl ⟨hac.symm, hbc_ne.symm⟩))
  have h30e := hother d a hda_e (pne (Or.inl ⟨had.symm, hbd.symm⟩))
  rw [two_mul_h0_eq] at h12e h23e h30e
  exact quad_pro_core hna hnb hnc hnd ⟨by linarith, by linarith⟩ h12e h23e h30e hd_ac hd_bd hab hbc
    hcd hda hc_a hc_b hc_c hc_d

/-- Direct proof of `JEJTVGB_quad_pro_concl` (`LocalAuto1.lean:502`). -/
theorem JEJTVGB_quad_pro_concl_proved : JEJTVGB_quad_pro_concl := by
  intro V E FF hclf _hpack hV hcard hnonedge ⟨vp, wp, hother, hpe, hplo, hphi⟩
  obtain ⟨v0, v1, v2, v3, hne01, hne02, hne03, hne12, hne13, hne23, hVeq,
    ⟨he01, he12, he23, he30⟩, ⟨hne_e02, hne_e13⟩, ⟨h01, h12, h23, h30⟩,
    hn0, hn1, hn2, hn3, hc0, hc1, hc2, hc3, htau⟩ := card4_setup hclf hV hcard
  have hd02 := hnonedge v0 v2 hne02 (hVeq ▸ by simp) (hVeq ▸ by simp) hne_e02
  have hd13 := hnonedge v1 v3 hne13 (hVeq ▸ by simp) (hVeq ▸ by simp) hne_e13
  rw [two_mul_h0_eq] at hplo
  have hvpV : vp ∈ V := hclf.1.1.1 (Set.mem_sUnion.mpr ⟨{vp, wp}, hpe, Set.mem_insert vp _⟩)
  have hwpV : wp ∈ V := hclf.1.1.1 (Set.mem_sUnion.mpr ⟨{vp, wp}, hpe, Set.mem_insert_of_mem _
    (Set.mem_singleton wp)⟩)
  have hne_pw : vp ≠ wp := fun h => by
    obtain ⟨hfin, hcard_e⟩ := hclf.1.1.2.1 {vp, wp} hpe
    rw [show hfin.toFinset = {vp} by ext x; simp [h], Finset.card_singleton] at hcard_e; omega
  have hcases : ({vp, wp} : Set V3) = {v0, v1} ∨ ({vp, wp} : Set V3) = {v1, v2} ∨
      ({vp, wp} : Set V3) = {v2, v3} ∨ ({vp, wp} : Set V3) = {v3, v0} := by
    rw [hVeq] at hvpV hwpV; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvpV hwpV
    rcases hvpV with rfl | rfl | rfl | rfl <;> rcases hwpV with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne_pw
      | exact absurd hpe hne_e02
      | exact absurd (by rw [Set.pair_comm]; exact hpe) hne_e02
      | exact absurd hpe hne_e13
      | exact absurd (by rw [Set.pair_comm]; exact hpe) hne_e13
      | exact Or.inl rfl
      | exact Or.inl (Set.pair_comm _ _)
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inl (Set.pair_comm _ _))
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact Or.inr (Or.inr (Or.inr (Set.pair_comm _ _)))
  rw [htau]
  rcases hcases with h01p | h12p | h23p | h30p
  · exact
      quad_pro_rot_case hn0 hn1 hn2 hn3 he12 he23 he30 hd02 hd13 h01 h12 h23 h30 hc0 hc1 hc2 hc3
        hne02 hne03 hne12 hne13 hne_pw h01p hplo hphi hother
  · have h := quad_pro_rot_case hn1 hn2 hn3 hn0 he23 he30 he01 hd13 (by rw [dist_comm]; exact hd02)
      h12 h23 h30 h01 hc1 hc2 hc3 hc0 hne13 hne01.symm hne23 hne02.symm hne_pw h12p hplo hphi hother
    linarith
  · have h := quad_pro_rot_case hn2 hn3 hn0 hn1 he30 he01 he12
      (by rw [dist_comm]; exact hd02) (by rw [dist_comm]; exact hd13)
      h23 h30 h01 h12 hc2 hc3 hc0 hc1 hne02.symm hne12.symm hne03.symm hne13.symm hne_pw h23p hplo
        hphi hother
    linarith
  · have h := quad_pro_rot_case hn3 hn0 hn1 hn2 he01 he12 he23 (by rw [dist_comm]; exact hd13) hd02
      h30 h01 h12 h23 hc3 hc0 hc1 hc2 hne13.symm hne23.symm hne01 hne02 hne_pw h30p hplo hphi hother
    linarith

end Kepler.Text.Local.QuadDirect
