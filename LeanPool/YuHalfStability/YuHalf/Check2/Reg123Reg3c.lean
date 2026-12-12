/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Ball
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Analytic

/-!
# `YuHalf.Check2.Reg123_Reg3c`: Soundness of Check 2 Region 3c (`[1/2, 63/64] × [255/256, 1]`)
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-- Exact `sh / z` identity on `0 < p0 < p1 ≤ 1` via dual reflection `u = 1 - p0`, `v = 1 - p1`. -/
theorem sh_div_z_upper {p0 p1 : ℝ} (hp0 : 0 < p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1) :
    ∃ ξ ∈ Set.Ioo (1 - p1) (1 - p0),
      sh_twoPt p0 p1 / (p1 - p0) =
        1 / (cL_real * (Real.sqrt (1 - p0) + Real.sqrt (1 - p1))) -
        1 / (cL_real * (Real.sqrt p0 + Real.sqrt p1)) +
        (1 - G_deriv1 ξ / (4 * cL_real)) := by
  set u := 1 - p0
  set v := 1 - p1
  set z := p1 - p0
  have hz : 0 < z := sub_pos.mpr hp01
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hvu : v < u := by dsimp [u, v]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hsub : Set.Icc v u ⊆ Set.Icc 0 1 := fun x hx => ⟨hv0.trans hx.1, hx.2.trans hu1.le⟩
  obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt_Ioo hvu (G_kern_continuousOn.mono hsub)
    (fun x hx => G_kern_hasDerivAt (lt_of_le_of_lt hv0 hx.1) (lt_of_lt_of_le hx.2 hu1.le))
  refine ⟨ξ, hξ, ?_⟩
  have hξ0 : 0 < ξ := lt_of_le_of_lt hv0 hξ.1
  rw [G_deriv1_eq_deriv hξ0]
  have hp0_eq : p0 = 1 - u := by dsimp [u]; ring
  have hp1_eq : p1 = 1 - v := by dsimp [v]; ring
  have hg0 : G_kern p0 = 2 * b_kern u - G_kern u := by rw [hp0_eq, G_kern_one_sub]
  have hg1 : G_kern p1 = 2 * b_kern v - G_kern v := by rw [hp1_eq, G_kern_one_sub]
  have huv_z : u - v = z := by dsimp [u, v, z]; ring
  rw [huv_z] at hmvt
  have hsu_pos : 0 < Real.sqrt u + Real.sqrt v :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (lt_of_le_of_lt hv0 hvu)) (Real.sqrt_nonneg _)
  have hsp_pos : 0 < Real.sqrt p0 + Real.sqrt p1 :=
    add_pos (Real.sqrt_pos.mpr hp0) (Real.sqrt_pos.mpr (hp0.trans hp01))
  have hdiff_uv : Real.sqrt u - Real.sqrt v = z / (Real.sqrt u + Real.sqrt v) := by
    rw [eq_div_iff hsu_pos.ne']
    have h1 := Real.sq_sqrt (hv0.trans hvu.le); have h2 := Real.sq_sqrt hv0
    dsimp [u, v, z] at *; nlinarith
  have hdiff_pq : Real.sqrt p1 - Real.sqrt p0 = z / (Real.sqrt p0 + Real.sqrt p1) := by
    rw [eq_div_iff hsp_pos.ne']
    have h1 := Real.sq_sqrt hp0.le; have h2 := Real.sq_sqrt (hp0.trans hp01).le
    dsimp [z] at *; nlinarith
  have hb_diff : b_kern u - b_kern v =
      2 * (z / (Real.sqrt u + Real.sqrt v) - z / (Real.sqrt p0 + Real.sqrt p1)) := by
    unfold b_kern
    have e1 : 1 - u = p0 := by dsimp [u]; ring
    have e2 : 1 - v = p1 := by dsimp [v]; ring
    rw [e1, e2]
    linarith [hdiff_uv, hdiff_pq]
  unfold sh_twoPt fSh_real
  have hsh_eq : (p1 - G_kern p1 / (4 * cL_real)) - (p0 - G_kern p0 / (4 * cL_real)) =
      z + (2 * (b_kern u - b_kern v) - (G_kern u - G_kern v)) / (4 * cL_real) := by
    rw [hg0, hg1]; dsimp [z]; ring
  rw [hsh_eq, hb_diff, hmvt]
  have hcL_ne : cL_real ≠ 0 := cL_real_pos.ne'
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp [hcL_ne, hz_ne, hsu_pos.ne', hsp_pos.ne']
  ring

/-- Pure-`ℝ` lower bound on `D_twoPt q0 q1 qd` in Region 3c Tag 1. -/
private theorem reg3c_D_symm_lower {q0 q1 qd dh uLo vLo kdUv_lb kdPq_lb w0Hi_ub : ℝ}
    (hq0 : 0 < q0) (hq01 : q0 < q1) (hq1 : q1 ≤ 1)
    (hqd0 : 0 < qd) (hqd_dh : qd ≤ dh) (hdh : dh < 1 / 16)
    (huLo0 : 0 < uLo) (huLo : uLo ≤ 1 - q0) (huHi : 1 - q0 ≤ 1 / 2)
    (hvLo0 : 0 ≤ vLo) (hvLo : vLo ≤ 1 - q1)
    (hkdUv : kdUv_lb ≤ Kd_real dh (1 - q1) (1 - q0))
    (hkdPq : kdPq_lb ≤ Kd_real dh q0 q1)
    (hw00 : 0 < w0Hi_ub)
    (hw0 : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 1 / 2 → w0_kern t ≤ w0Hi_ub) :
    qd * (1 - qd) * (q1 - q0) ^ 2 *
      ((4 * kdUv_lb + 4 * kdPq_lb) - w0Hi_ub / ((1 - dh) * (Real.sqrt uLo + Real.sqrt vLo))) ≤
    D_twoPt q0 q1 qd := by
  set u := 1 - q0
  set v := 1 - q1
  set z := q1 - q0
  have hdh2 : dh ≤ 1 / 2 := by linarith
  have hqd2 : qd ≤ 1 / 2 := hqd_dh.trans hdh2
  have hv_nn : 0 ≤ v := hvLo0.trans hvLo
  have hvu : v < u := by dsimp [u, v]; linarith
  have hkdUv_le : kdUv_lb ≤ Kd_real qd v u :=
    hkdUv.trans (Kd_real_anti_d hqd0 hqd_dh hdh2 hv_nn hvu.le (lt_of_le_of_lt hv_nn hvu))
  have hkdPq_le : kdPq_lb ≤ Kd_real qd q0 q1 :=
    hkdPq.trans (Kd_real_anti_d hqd0 hqd_dh hdh2 hq0.le hq01.le (hq0.trans hq01))
  have hD_vu : D_twoPt v u qd ≤ w0Hi_ub * qd * z ^ 2 / (Real.sqrt u + Real.sqrt v) := by
    have h := D_twoPt_le_of_neg_d2_le_div_sqrt hv_nn hvu (by dsimp [u]; linarith)
      hqd0.le hqd2 hw00.le (fun w hw => by
        have hw_pos : 0 < w := lt_of_le_of_lt hv_nn hw.1
        have hw_half : w ≤ 1 / 2 := hw.2.le.trans huHi
        set tw := Real.sqrt w
        have htw_pos : 0 < tw := Real.sqrt_pos.mpr hw_pos
        have htw_sq : tw ^ 2 = w := Real.sq_sqrt hw_pos.le
        have htw_34 : tw ≤ 3 / 4 := by nlinarith [htw_sq, hw_half]
        have hd2 := (G_deriv_corner_zero htw_pos htw_34).2.1
        rw [htw_sq] at hd2; rw [hd2]
        exact div_le_div_of_nonneg_right (hw0 tw htw_pos.le (by linarith)) htw_pos.le)
    have huv_eq : u - v = z := by dsimp [u, v, z]; ring
    rwa [huv_eq] at h
  have hsuLo_pos : 0 < Real.sqrt uLo + Real.sqrt vLo :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr huLo0) (Real.sqrt_nonneg _)
  have hsu_ge : Real.sqrt uLo + Real.sqrt vLo ≤ Real.sqrt u + Real.sqrt v :=
    add_le_add (Real.sqrt_le_sqrt huLo) (Real.sqrt_le_sqrt hvLo)
  have h1mdh_pos : 0 < 1 - dh := by linarith
  have h1mqd_ge : 1 - dh ≤ 1 - qd := by linarith
  set rem_val := w0Hi_ub / ((1 - dh) * (Real.sqrt uLo + Real.sqrt vLo))
  have hD_vu_le : D_twoPt v u qd ≤ qd * (1 - qd) * z ^ 2 * rem_val := by
    have h1 : w0Hi_ub / ((1 - qd) * (Real.sqrt u + Real.sqrt v)) ≤ rem_val :=
      div_le_div_of_nonneg_left hw00.le (mul_pos h1mdh_pos hsuLo_pos)
        (mul_le_mul h1mqd_ge hsu_ge hsuLo_pos.le (h1mdh_pos.le.trans h1mqd_ge))
    calc D_twoPt v u qd ≤ w0Hi_ub * qd * z ^ 2 / (Real.sqrt u + Real.sqrt v) := hD_vu
      _ = qd * (1 - qd) * z ^ 2 * (w0Hi_ub / ((1 - qd) * (Real.sqrt u + Real.sqrt v))) := by
          have h1mqd_ne : 1 - qd ≠ 0 := (h1mdh_pos.trans_le h1mqd_ge).ne'
          have hsu_ne : Real.sqrt u + Real.sqrt v ≠ 0 := (hsuLo_pos.trans_le hsu_ge).ne'
          field_simp [h1mqd_ne, hsu_ne]
      _ ≤ qd * (1 - qd) * z ^ 2 * rem_val :=
          mul_le_mul_of_nonneg_left h1
            (mul_nonneg (mul_nonneg hqd0.le (h1mdh_pos.le.trans h1mqd_ge)) (sq_nonneg _))
  have hsym := D_twoPt_symm_kd_eq hq0.le hq01 hq1 hqd0 hqd2
  change D_twoPt q0 q1 qd =
    4 * qd * (1 - qd) * z ^ 2 * (Kd_real qd v u + Kd_real qd q0 q1) - D_twoPt v u qd at hsym
  rw [hsym]
  have hqd1_nn : 0 ≤ qd * (1 - qd) * z ^ 2 :=
    mul_nonneg (mul_nonneg hqd0.le (h1mdh_pos.le.trans h1mqd_ge)) (sq_nonneg _)
  have hkd_sum : 4 * kdUv_lb + 4 * kdPq_lb ≤ 4 * (Kd_real qd v u + Kd_real qd q0 q1) := by
    linarith [hkdUv_le, hkdPq_le]
  have hmain : qd * (1 - qd) * z ^ 2 * (4 * kdUv_lb + 4 * kdPq_lb) ≤
      4 * qd * (1 - qd) * z ^ 2 * (Kd_real qd v u + Kd_real qd q0 q1) := by
    calc qd * (1 - qd) * z ^ 2 * (4 * kdUv_lb + 4 * kdPq_lb)
        ≤ qd * (1 - qd) * z ^ 2 * (4 * (Kd_real qd v u + Kd_real qd q0 q1)) :=
          mul_le_mul_of_nonneg_left hkd_sum hqd1_nn
      _ = 4 * qd * (1 - qd) * z ^ 2 * (Kd_real qd v u + Kd_real qd q0 q1) := by ring
  linarith [hD_vu_le, hmain]

/-- Pure-`ℝ` `sh / z` upper bound `shZ2` in Region 3c Tag 1. -/
private theorem reg3c_sh_div_z_le {q0 q1 p0a p0b p1b gpU_lb : ℝ}
    (hq0 : 0 < q0) (hq01 : q0 < q1) (hq1 : q1 ≤ 1)
    (hp0a_lo : 1 / 2 ≤ p0a) (hq0_lo : p0a ≤ q0) (hq0_hi : q0 ≤ p0b) (hp0b_hi : p0b ≤ 63 / 64)
    (hq1_hi : q1 ≤ p1b) (hgp : gpU_lb ≤ G_deriv1 (1 - p0a)) :
    sh_twoPt q0 q1 / (q1 - q0) ≤
      (1 / (cL_real * (Real.sqrt (1 - p0b) + Real.sqrt (1 - p1b))) -
       1 / (cL_real * (Real.sqrt p0b + Real.sqrt p1b))) +
      (1 - gpU_lb / (4 * cL_real)) := by
  obtain ⟨ξ, hξ, hsh_id⟩ := sh_div_z_upper hq0 hq01 hq1
  rw [hsh_id]
  have huLo_pos : 0 < 1 - p0b := by linarith
  have hsuLo_pos : 0 < Real.sqrt (1 - p0b) + Real.sqrt (1 - p1b) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr huLo_pos) (Real.sqrt_nonneg _)
  have hsu_ge : Real.sqrt (1 - p0b) + Real.sqrt (1 - p1b) ≤
      Real.sqrt (1 - q0) + Real.sqrt (1 - q1) :=
    add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have ht1 : 1 / (cL_real * (Real.sqrt (1 - q0) + Real.sqrt (1 - q1))) ≤
      1 / (cL_real * (Real.sqrt (1 - p0b) + Real.sqrt (1 - p1b))) :=
    one_div_le_one_div_of_le (mul_pos cL_real_pos hsuLo_pos)
      (mul_le_mul_of_nonneg_left hsu_ge cL_real_pos.le)
  have hsp_pos : 0 < Real.sqrt q0 + Real.sqrt q1 :=
    add_pos (Real.sqrt_pos.mpr hq0) (Real.sqrt_pos.mpr (hq0.trans hq01))
  have hsp_le : Real.sqrt q0 + Real.sqrt q1 ≤ Real.sqrt p0b + Real.sqrt p1b :=
    add_le_add (Real.sqrt_le_sqrt hq0_hi) (Real.sqrt_le_sqrt hq1_hi)
  have ht2 : 1 / (cL_real * (Real.sqrt p0b + Real.sqrt p1b)) ≤
      1 / (cL_real * (Real.sqrt q0 + Real.sqrt q1)) :=
    one_div_le_one_div_of_le (mul_pos cL_real_pos hsp_pos)
      (mul_le_mul_of_nonneg_left hsp_le cL_real_pos.le)
  have hgp_le : gpU_lb ≤ G_deriv1 ξ := by
    calc gpU_lb ≤ G_deriv1 (1 - p0a) := hgp
      _ ≤ G_deriv1 ξ :=
        G_deriv1_strictAntiOn.antitoneOn
          ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          ⟨by linarith [hξ.1, hξ.2], by linarith⟩
          (by linarith [hξ.2])
  have ht3 : 1 - G_deriv1 ξ / (4 * cL_real) ≤ 1 - gpU_lb / (4 * cL_real) := by
    linarith [div_le_div_of_nonneg_right hgp_le four_cL_real_pos.le]
  linarith

theorem lbOf_le_of_ok {X : B} {x : ℝ} (hm : Bmem X x) (hok : X.ok = true) : X.lbOf ≤ x :=
  ((Bin_iff_Icc X x).mp (hm hok)).1

theorem le_ubOf_of_ok {X : B} {x : ℝ} (hm : Bmem X x) (hok : X.ok = true) : x ≤ X.ubOf :=
  ((Bin_iff_Icc X x).mp (hm hok)).2

private theorem reg3cDirectComparison (b : BandSpec) (hb : b.Valid)
    (p0a p0b p1a p1b dlB dhB : B) (q0 q1 qd : ℝ)
    (hLeaf : (have zPt := p1a.sub p0b;
      have dHiPt :=
        ((((GArb (p0b.add (dhB.mul zPt))).add (GArb (p1a.sub (dhB.mul zPt)))).sub
          (GArb p0b)).sub (GArb p1a)).div B.two;
      have dOverD := dHiPt.lowerBall.div dhB;
      have g0Lo := (GValEncl p0a p0b).lowerBall;
      have g1Lo := (GValEncl p1a p1b).lowerBall;
      have spLo := (b.al.toB.mul g1Lo).add ((B.one.sub b.al.toB).mul g0Lo);
      have dLoC := dlB.mul dOverD;
      have shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall;
      have lbDir := (((dOverS2Arb dlB).mul dOverD).mul (spLo.add (b.lam.toB.mul dLoC))).div shHi.sq;
      band dOverD.pos (band shHi.pos (b.mu.toB.lt lbDir))) =
      true)
    (hSub : ExactSubBox pMid pQuad (B.one.sub delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall
      p0a p0b p1a p1b dlB dhB q0 q1 qd)
    (hqd0 : 0 < qd) (hq0_hi : q0 ≤ p0b.mid) (hq1_lo : p1a.mid ≤ q1) (hdl_qd : dlB.mid ≤ qd)
    (hqd_dh : qd ≤ dhB.mid) (hdh_lt16 : dhB.mid < 1 / 16) (hdh_pos : 0 < dhB.mid)
    (hqd16 : qd ≤ 1 / 16) (hqd2 : qd ≤ 1 / 2) (hdh2 : dhB.mid ≤ 1 / 2) (hq0_pos : 0 < q0)
    (hq1_le1 : q1 ≤ 1) (hp0b_nn : 0 ≤ p0b.mid) (hp0b_le1 : p0b.mid ≤ 1) (hp1a_nn : 0 ≤ p1a.mid)
    (hp1a_le1 : p1a.mid ≤ 1) (hD_nn : 0 ≤ D_twoPt q0 q1 qd) (hsh_nn : 0 ≤ sh_twoPt q0 q1)
    (hs_pos : 0 < s_real qd) (hal_pos : 0 < b.alR) (hal1_nn : 0 ≤ 1 - b.alR)
    (hlam_pos : 0 < b.lamR) (hmem_p0b : Bmem p0b p0b.mid) (hmem_p1a : Bmem p1a p1a.mid)
    (hmem_dl : Bmem dlB dlB.mid) (hmem_dh : Bmem dhB dhB.mid)
    (hmem_g0 : Bmem (GValEncl p0a p0b) (G_kern q0))
    (hmem_g1 : Bmem (GValEncl p1a p1b) (G_kern q1))
    (hmem_sh : Bmem (shEnclNonneg p0a p0b p1a p1b) (sh_twoPt q0 q1))
    (hcond : band dlB.pos (p0b.lt p1a) = true) :
    b.muR * s_real qd ^ 2 * sh_twoPt q0 q1 ^ 2 ≤
      D_twoPt q0 q1 qd * (Spair_twoPt b.alR q0 q1 + b.lamR * D_twoPt q0 q1 qd) := by
  dsimp only at hLeaf
  obtain ⟨hdl_posB, hp0b1aB⟩ := band_eq_true_iff.mp hcond
  obtain ⟨hdOverD_posB, hrest⟩ := band_eq_true_iff.mp hLeaf
  obtain ⟨hshHi_posB, hmu_ltB⟩ := band_eq_true_iff.mp hrest
  have hp0b_lt_p1a : p0b.mid < p1a.mid := B.lt_sound hp0b1aB hmem_p0b hmem_p1a
  generalize hdHiPt_eq : B.div (B.sub (B.sub (B.add
    (GArb (B.add p0b (B.mul dhB (B.sub p1a p0b))))
    (GArb (B.sub p1a (B.mul dhB (B.sub p1a p0b))))) (GArb p0b)) (GArb p1a)) B.two = dHiPt at *
  generalize hdOverD_eq : B.div dHiPt.lowerBall dhB = dOverD at *
  generalize hspLo_eq : B.add (B.mul b.al.toB (GValEncl p1a p1b).lowerBall)
    (B.mul (B.sub B.one b.al.toB) (GValEncl p0a p0b).lowerBall) = spLo at *
  generalize hshHi_eq : (shEnclNonneg p0a p0b p1a p1b).upperBall = shHi at *
  generalize hlbDir_eq : B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
    (B.add spLo (B.mul b.lam.toB (B.mul dlB dOverD)))) (B.sq shHi) = lbDir at *
  have hok_dHiPt : dHiPt.ok = true := by
    have h1 := hdOverD_posB; rw [← hdOverD_eq] at h1
    have h2 := (B.ok_div (B.ok_pos h1)).1
    rwa [B.ok_lowerBall] at h2
  have hok_sh : (shEnclNonneg p0a p0b p1a p1b).ok = true := by
    have h1 := hshHi_posB; rw [← hshHi_eq] at h1
    have h2 := B.ok_pos h1; rwa [B.ok_upperBall] at h2
  have hok_spLo : spLo.ok = true := by
    have h1 := (B.ok_lt hmu_ltB).2; rw [← hlbDir_eq] at h1
    have h2 := (B.ok_mul (B.ok_div h1).1).2
    rw [B.ok_add] at h2; exact (band_eq_true_iff.mp h2).1
  have hok_g1 : (GValEncl p1a p1b).ok = true := by
    have ha := hok_spLo; rw [← hspLo_eq, B.ok_add] at ha
    have h2 := (B.ok_mul (band_eq_true_iff.mp ha).1).2
    rwa [B.ok_lowerBall] at h2
  have hok_g0 : (GValEncl p0a p0b).ok = true := by
    have ha := hok_spLo; rw [← hspLo_eq, B.ok_add] at ha
    have h2 := (B.ok_mul (band_eq_true_iff.mp ha).2).2
    rwa [B.ok_lowerBall] at h2
  have hmem_dHiPt : Bmem dHiPt (D_twoPt p0b.mid p1a.mid dhB.mid) := by
    rw [← hdHiPt_eq]; unfold D_twoPt
    exact Bmem_div
      (Bmem_sub (Bmem_sub
        (Bmem_add
          (Bmem_GArb (Bmem_add hmem_p0b (Bmem_mul hmem_dh (Bmem_sub hmem_p1a hmem_p0b)))
            (by nlinarith only [hp0b_nn, hdh_pos, hp0b_lt_p1a])
            (by nlinarith only [hp1a_le1, hdh_lt16, hp0b_lt_p1a]))
          (Bmem_GArb (Bmem_sub hmem_p1a (Bmem_mul hmem_dh (Bmem_sub hmem_p1a hmem_p0b)))
            (by nlinarith only [hp0b_nn, hdh_lt16, hp0b_lt_p1a])
            (by nlinarith only [hp1a_le1, hdh_pos, hp0b_lt_p1a])))
        (Bmem_GArb hmem_p0b hp0b_nn hp0b_le1))
        (Bmem_GArb hmem_p1a hp1a_nn hp1a_le1))
      Bmem_two
  have hdHiPt_le : dHiPt.lbOf ≤ D_twoPt p0b.mid p1a.mid dhB.mid :=
    lbOf_le_of_ok hmem_dHiPt hok_dHiPt
  set dOverD_val := dHiPt.lbOf / dhB.mid
  have hmem_dOverD : Bmem dOverD dOverD_val := by
    rw [← hdOverD_eq]; exact Bmem_div (Bmem_lowerBall_lbOf dHiPt) hmem_dh
  have hdOverD_pos : 0 < dOverD_val := B.pos_sound hdOverD_posB hmem_dOverD
  have hD_mono_pq : D_twoPt p0b.mid p1a.mid qd ≤ D_twoPt q0 q1 qd :=
    (D_twoPt_anti_p0 hq0_pos.le hq0_hi hp0b_lt_p1a.le hp1a_le1 hqd0 hqd2).trans
      (D_twoPt_mono_p1 hq0_pos.le (hq0_hi.trans hp0b_lt_p1a.le) hq1_lo hq1_le1 hqd0 hqd2)
  have hdOverD_le : dOverD_val ≤ D_twoPt q0 q1 qd / qd := by
    calc dOverD_val ≤ D_twoPt p0b.mid p1a.mid dhB.mid / dhB.mid :=
          div_le_div_of_nonneg_right hdHiPt_le hdh_pos.le
      _ ≤ D_twoPt p0b.mid p1a.mid qd / qd :=
          D_twoPt_div_d_anti hp0b_nn hp0b_lt_p1a.le hp1a_le1 hqd0 hqd_dh hdh2
      _ ≤ D_twoPt q0 q1 qd / qd :=
          div_le_div_of_nonneg_right hD_mono_pq hqd0.le
  set dLoC_val := dlB.mid * dOverD_val
  have hdLoC_le : dLoC_val ≤ D_twoPt q0 q1 qd := by
    calc dlB.mid * dOverD_val ≤ qd * (D_twoPt q0 q1 qd / qd) :=
          mul_le_mul hdl_qd hdOverD_le hdOverD_pos.le hqd0.le
      _ = D_twoPt q0 q1 qd := mul_div_cancel₀ _ hqd0.ne'
  set spLo_val := b.alR * (GValEncl p1a p1b).lbOf + (1 - b.alR) * (GValEncl p0a p0b).lbOf
  have hmem_spLo : Bmem spLo spLo_val := by
    rw [← hspLo_eq]
    exact Bmem_add (Bmem_mul (Bmem_RatPair_toB b.al) (Bmem_lowerBall_lbOf _))
      (Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al)) (Bmem_lowerBall_lbOf _))
  have hspLo_le : spLo_val ≤ Spair_twoPt b.alR q0 q1 := by
    unfold Spair_twoPt
    exact add_le_add
      (mul_le_mul_of_nonneg_left (lbOf_le_of_ok hmem_g1 hok_g1) hal_pos.le)
      (mul_le_mul_of_nonneg_left (lbOf_le_of_ok hmem_g0 hok_g0) hal1_nn)
  have htot_le : spLo_val + b.lamR * dLoC_val ≤
      Spair_twoPt b.alR q0 q1 + b.lamR * D_twoPt q0 q1 qd :=
    add_le_add hspLo_le (mul_le_mul_of_nonneg_left hdLoC_le hlam_pos.le)
  obtain ⟨ds2_val, hmem_ds2, hds2_ge, hds2_le⟩ :=
    dOverS2Arb_subbox_bound hb hSub.ex_x2 hSub.b2_lo hdl_qd hqd0 hqd16
  have hds2_pos : 0 < ds2_val := by linarith only [hds2_ge]
  set shHi_val := (shEnclNonneg p0a p0b p1a p1b).ubOf
  have hmem_shHi : Bmem shHi shHi_val := by rw [← hshHi_eq]; exact Bmem_upperBall_ubOf _
  have hshHi_pos : 0 < shHi_val := B.pos_sound hshHi_posB hmem_shHi
  have hsh2_le : (sh_twoPt q0 q1) ^ 2 ≤ shHi_val ^ 2 :=
    pow_le_pow_left₀ hsh_nn (le_ubOf_of_ok hmem_sh hok_sh) 2
  set lbDir_val := ((ds2_val * dOverD_val) * (spLo_val + b.lamR * dLoC_val)) / shHi_val ^ 2
  have hmem_lbDir : Bmem lbDir lbDir_val := by
    rw [← hlbDir_eq]
    exact Bmem_div (Bmem_mul (Bmem_mul hmem_ds2 hmem_dOverD)
      (Bmem_add hmem_spLo (Bmem_mul (Bmem_RatPair_toB b.lam) (Bmem_mul hmem_dl hmem_dOverD))))
      (Bmem_sq hmem_shHi)
  have hmu_lt : b.muR < lbDir_val := B.lt_sound hmu_ltB (Bmem_RatPair_toB b.mu) hmem_lbDir
  have hlb_pos : 0 < lbDir_val := lt_trans hb.mu_pos hmu_lt
  have htot_pos : 0 < spLo_val + b.lamR * dLoC_val := by
    dsimp [lbDir_val] at hlb_pos
    rw [div_pos_iff_of_pos_right (pow_pos hshHi_pos 2)] at hlb_pos
    exact pos_of_mul_pos_right hlb_pos (mul_pos hds2_pos hdOverD_pos).le
  have hds2_s2 : ds2_val * (s_real qd) ^ 2 ≤ qd := by
    rw [dOverS2_real_eq hqd0 hqd2, le_div_iff₀ (pow_pos hs_pos 2)] at hds2_le
    exact hds2_le
  have hd_prod : (ds2_val * (s_real qd) ^ 2) * dOverD_val ≤ D_twoPt q0 q1 qd := by
    calc (ds2_val * (s_real qd) ^ 2) * dOverD_val
        ≤ qd * (D_twoPt q0 q1 qd / qd) :=
          mul_le_mul hds2_s2 hdOverD_le hdOverD_pos.le hqd0.le
      _ = D_twoPt q0 q1 qd := mul_div_cancel₀ _ hqd0.ne'
  calc b.muR * (s_real qd) ^ 2 * (sh_twoPt q0 q1) ^ 2
      ≤ b.muR * (s_real qd) ^ 2 * shHi_val ^ 2 :=
        mul_le_mul_of_nonneg_left hsh2_le (mul_nonneg hb.mu_pos.le (sq_nonneg _))
    _ ≤ lbDir_val * (s_real qd) ^ 2 * shHi_val ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmu_lt.le (sq_nonneg _)) (sq_nonneg _)
    _ = ((ds2_val * (s_real qd) ^ 2) * dOverD_val) * (spLo_val + b.lamR * dLoC_val) := by
        dsimp [lbDir_val]
        have hsh_ne : shHi_val ^ 2 ≠ 0 := (pow_pos hshHi_pos 2).ne'
        field_simp [hsh_ne]
    _ ≤ D_twoPt q0 q1 qd * (Spair_twoPt b.alR q0 q1 + b.lamR * D_twoPt q0 q1 qd) :=
        mul_le_mul hd_prod htot_le htot_pos.le hD_nn

private theorem reg3cSymmetricComparison (b : BandSpec) (hb : b.Valid)
    (p0a p0b p1a p1b dlB dhB : B) (q0 q1 qd : ℝ)
    (hSub : ExactSubBox pMid pQuad (B.one.sub delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall
      p0a p0b p1a p1b dlB dhB q0 q1 qd)
    (hqd0 : 0 < qd) (hp0a_lo : 1 / 2 ≤ p0a.mid) (hp0b_hi : p0b.mid ≤ 63 / 64)
    (hq0_lo : p0a.mid ≤ q0) (hq0_hi : q0 ≤ p0b.mid) (hq1_lo : p1a.mid ≤ q1)
    (hq1_hi : q1 ≤ p1b.mid) (hdl_qd : dlB.mid ≤ qd) (hqd16 : qd ≤ 1 / 16) (hqd2 : qd ≤ 1 / 2)
    (hq0_pos : 0 < q0) (hq01 : q0 < q1) (hq1_le1 : q1 ≤ 1) (hD_nn : 0 ≤ D_twoPt q0 q1 qd)
    (hsh_nn : 0 ≤ sh_twoPt q0 q1) (hs_pos : 0 < s_real qd) (hal_pos : 0 < b.alR)
    (hal1_nn : 0 ≤ 1 - b.alR) (hlam_pos : 0 < b.lamR) (hmem_p0a : Bmem p0a p0a.mid)
    (hmem_p0b : Bmem p0b p0b.mid) (hmem_p1a : Bmem p1a p1a.mid) (hmem_p1b : Bmem p1b p1b.mid)
    (hmem_dl : Bmem dlB dlB.mid) (hmem_g0 : Bmem (GValEncl p0a p0b) (G_kern q0))
    (hmem_g1 : Bmem (GValEncl p1a p1b) (G_kern q1))
    (hmem_sh : Bmem (shEnclNonneg p0a p0b p1a p1b) (sh_twoPt q0 q1))
    (hp0b_lt_p1a : p0b.mid < p1a.mid) (dOverDz2 spLo : B)
    (hspLo_eq : (b.al.toB.mul (GValEncl p1a p1b).lowerBall).add
      ((B.one.sub b.al.toB).mul (GValEncl p0a p0b).lowerBall) = spLo)
    (dLoC : B)
    (hdLoC_eq : (if dlB.exactEq B.zero = true then B.zero
      else (dlB.mul (B.one.sub dlB)).mul ((p1a.sub p0b).sq.mul dOverDz2)) = dLoC)
    (shZ1_raw : B)
    (hshZ1_eq : (shEnclNonneg p0a p0b p1a p1b).upperBall.div (p1a.sub p0b) = shZ1_raw)
    (shZ2_raw : B)
    (hshZ2_eq : ((B.one.div (cL.mul
      ((B.one.sub p0b).sqrtNonneg.add (B.one.sub p1b).sqrtNonneg))).sub
            (B.one.div (cL.mul (p0b.sqrtNonneg.add p1b.sqrtNonneg)))).add
        (B.one.sub ((GDerivPt (B.one.sub p0a)).lowerBall.div fourL)) =
      shZ2_raw) (shZ : B) (hshZ_eq : shZ1_raw.upperBall.min shZ2_raw.upperBall = shZ)
    (hshZ_posB : shZ.pos = true) (lbK : B)
    (hlbK_eq : ((((KOdeArb dlB).div B.four).mul dOverDz2).mul
      (spLo.add (b.lam.toB.mul dLoC))).div shZ.sq = lbK)
    (hmu_ltB : b.mu.toB.lt lbK = true) (hok_shZ1 : shZ1_raw.ok = true)
    (hok_shEncl : (shEnclNonneg p0a p0b p1a p1b).ok = true) (hok_shZ2 : shZ2_raw.ok = true)
    (hok_gpU : (GDerivPt (B.one.sub p0a)).ok = true) (hok_g1 : (GValEncl p1a p1b).ok = true)
    (hok_g0 : (GValEncl p0a p0b).ok = true)
    (dOverDz2_val : ℝ) (hmem_dOverDz2 : Bmem dOverDz2 dOverDz2_val)
    (hdOverDz2_pos : 0 < dOverDz2_val)
    (hD_lo : qd * (1 - qd) * (q1 - q0) ^ 2 * dOverDz2_val ≤ D_twoPt q0 q1 qd) :
    b.muR * s_real qd ^ 2 * sh_twoPt q0 q1 ^ 2 ≤
      D_twoPt q0 q1 qd * (Spair_twoPt b.alR q0 q1 + b.lamR * D_twoPt q0 q1 qd) := by
  -- `dLoC` bound
  have hdLoC_ex : ∃ dLoC_val : ℝ, Bmem dLoC dLoC_val ∧ dLoC_val ≤ D_twoPt q0 q1 qd := by
    rw [← hdLoC_eq]
    by_cases hdz : B.exactEq dlB B.zero = true
    · rw [ite_eq_left hdz]; exact ⟨0, Bmem_zero, hD_nn⟩
    · rw [ite_eq_right hdz]
      refine ⟨(dlB.mid * (1 - dlB.mid)) * ((p1a.mid - p0b.mid) ^ 2 * dOverDz2_val),
        Bmem_mul (Bmem_mul hmem_dl (Bmem_sub Bmem_one hmem_dl))
          (Bmem_mul (Bmem_sq (Bmem_sub hmem_p1a hmem_p0b)) hmem_dOverDz2), ?_⟩
      have hdl_le : dlB.mid * (1 - dlB.mid) ≤ qd * (1 - qd) :=
        dl_one_sub_dl_le_d_one_sub_d hdl_qd hqd0.le hqd2
      have hzPt_pos : 0 ≤ p1a.mid - p0b.mid := sub_nonneg.mpr hp0b_lt_p1a.le
      have hzPt_le : p1a.mid - p0b.mid ≤ q1 - q0 := by linarith only [hq0_hi, hq1_lo]
      have hz2_le : (p1a.mid - p0b.mid) ^ 2 * dOverDz2_val ≤ (q1 - q0) ^ 2 * dOverDz2_val :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hzPt_pos hzPt_le 2) hdOverDz2_pos.le
      have hprod := mul_le_mul_of_nonneg_right_val
        (mul_nonneg (sq_nonneg _) hdOverDz2_pos.le) hz2_le hdl_le
        (mul_nonneg hqd0.le (by linarith only [hqd2]))
      calc (dlB.mid * (1 - dlB.mid)) * ((p1a.mid - p0b.mid) ^ 2 * dOverDz2_val)
          = ((p1a.mid - p0b.mid) ^ 2 * dOverDz2_val) * (dlB.mid * (1 - dlB.mid)) := mul_comm
            _ _
        _ ≤ ((q1 - q0) ^ 2 * dOverDz2_val) * (qd * (1 - qd)) := hprod
        _ = qd * (1 - qd) * (q1 - q0) ^ 2 * dOverDz2_val := by ring
        _ ≤ D_twoPt q0 q1 qd := hD_lo
  obtain ⟨dLoC_val, hmem_dLoC, hdLoC_le⟩ := hdLoC_ex
  -- `Spair_twoPt + lam * D_twoPt` lower bound
  set spLo_val := b.alR * (GValEncl p1a p1b).lbOf + (1 - b.alR) * (GValEncl p0a p0b).lbOf
  have hmem_spLo : Bmem spLo spLo_val := by
    rw [← hspLo_eq]
    exact Bmem_add (Bmem_mul (Bmem_RatPair_toB b.al) (Bmem_lowerBall_lbOf _))
      (Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al)) (Bmem_lowerBall_lbOf _))
  have hspLo_le : spLo_val ≤ Spair_twoPt b.alR q0 q1 := by
    unfold Spair_twoPt
    exact add_le_add
      (mul_le_mul_of_nonneg_left (lbOf_le_of_ok hmem_g1 hok_g1) hal_pos.le)
      (mul_le_mul_of_nonneg_left (lbOf_le_of_ok hmem_g0 hok_g0) hal1_nn)
  have htot_le : spLo_val + b.lamR * dLoC_val ≤
      Spair_twoPt b.alR q0 q1 + b.lamR * D_twoPt q0 q1 qd :=
    add_le_add hspLo_le (mul_le_mul_of_nonneg_left hdLoC_le hlam_pos.le)
  -- `sh / z` upper bounds `shZ1` and `shZ2`
  have hz_pos : 0 < q1 - q0 := sub_pos.mpr hq01
  have hshZ1_le : sh_twoPt q0 q1 / (q1 - q0) ≤ shZ1_raw.ubOf := by
    have hsh_le : sh_twoPt q0 q1 ≤ (shEnclNonneg p0a p0b p1a p1b).ubOf :=
      le_ubOf_of_ok hmem_sh hok_shEncl
    have hz_ge : p1a.mid - p0b.mid ≤ q1 - q0 := by linarith only [hq0_hi, hq1_lo]
    have hzPt_pos : 0 < p1a.mid - p0b.mid := sub_pos.mpr hp0b_lt_p1a
    have hmem1 : Bmem shZ1_raw ((shEnclNonneg p0a p0b p1a p1b).ubOf / (p1a.mid - p0b.mid)) :=
      by
      rw [← hshZ1_eq]; exact Bmem_div (Bmem_upperBall_ubOf _) (Bmem_sub hmem_p1a hmem_p0b)
    calc sh_twoPt q0 q1 / (q1 - q0)
        ≤ sh_twoPt q0 q1 / (p1a.mid - p0b.mid) :=
          div_le_div_of_nonneg_left hsh_nn hzPt_pos hz_ge
      _ ≤ (shEnclNonneg p0a p0b p1a p1b).ubOf / (p1a.mid - p0b.mid) :=
          div_le_div_of_nonneg_right hsh_le hzPt_pos.le
      _ ≤ shZ1_raw.ubOf := le_ubOf_of_ok hmem1 hok_shZ1
  have hshZ2_le : sh_twoPt q0 q1 / (q1 - q0) ≤ shZ2_raw.ubOf := by
    have hmem_gpU : Bmem (GDerivPt (B.sub B.one p0a)) (G_deriv1 (1 - p0a.mid)) :=
      Bmem_GDerivPt (Bmem_sub Bmem_one hmem_p0a)
        (by linarith only [hq0_lo, hq0_hi, hp0b_hi]) (by linarith only [hp0a_lo])
    have hgp_lb : (GDerivPt (B.sub B.one p0a)).lbOf ≤ G_deriv1 (1 - p0a.mid) :=
      lbOf_le_of_ok hmem_gpU hok_gpU
    have hmem2 : Bmem shZ2_raw
        ((1 / (cL_real * (Real.sqrt (1 - p0b.mid) + Real.sqrt (1 - p1b.mid))) -
          1 / (cL_real * (Real.sqrt p0b.mid + Real.sqrt p1b.mid))) +
         (1 - (GDerivPt (B.sub B.one p0a)).lbOf / (4 * cL_real))) := by
      rw [← hshZ2_eq]
      exact Bmem_add
        (Bmem_sub
          (Bmem_div Bmem_one (Bmem_mul Bmem_cL
            (Bmem_add (Bmem_sqrtNonneg (Bmem_sub Bmem_one hmem_p0b))
              (Bmem_sqrtNonneg (Bmem_sub Bmem_one hmem_p1b)))))
          (Bmem_div Bmem_one (Bmem_mul Bmem_cL
            (Bmem_add (Bmem_sqrtNonneg hmem_p0b) (Bmem_sqrtNonneg hmem_p1b)))))
        (Bmem_sub Bmem_one (Bmem_div (Bmem_lowerBall_lbOf _) (Bmem_mul Bmem_four Bmem_cL)))
    exact (reg3c_sh_div_z_le hq0_pos hq01 hq1_le1 hp0a_lo hq0_lo hq0_hi hp0b_hi hq1_hi
      hgp_lb).trans
      (le_ubOf_of_ok hmem2 hok_shZ2)
  set shZ_val := min shZ1_raw.ubOf shZ2_raw.ubOf
  have hmem_shZ : Bmem shZ shZ_val := by
    rw [← hshZ_eq]; exact Bmem_min (Bmem_upperBall_ubOf _) (Bmem_upperBall_ubOf _)
  have hshZ_pos : 0 < shZ_val := B.pos_sound hshZ_posB hmem_shZ
  have hsh_le : sh_twoPt q0 q1 ≤ shZ_val * (q1 - q0) :=
    (div_le_iff₀ hz_pos).mp (le_min hshZ1_le hshZ2_le)
  have hsh2_le : (sh_twoPt q0 q1) ^ 2 ≤ shZ_val ^ 2 * (q1 - q0) ^ 2 := by
    calc (sh_twoPt q0 q1) ^ 2 ≤ (shZ_val * (q1 - q0)) ^ 2 := pow_le_pow_left₀ hsh_nn hsh_le 2
      _ = shZ_val ^ 2 * (q1 - q0) ^ 2 := by ring
  -- `KOdeArb` and final comparison
  obtain ⟨klo_val, hmem_klo, hklo_ge, hklo_le⟩ :=
    KOdeArb_subbox_bound hb hSub.ex_x2 hSub.b2_lo hdl_qd hqd0 hqd16
  have hklo_pos : 0 < klo_val := by linarith only [hklo_ge]
  set lbK_val := (((klo_val / 4) * dOverDz2_val) * (spLo_val + b.lamR * dLoC_val)) / shZ_val
    ^ 2
  have hmem_lbK : Bmem lbK lbK_val := by
    rw [← hlbK_eq]
    exact Bmem_div
      (Bmem_mul (Bmem_mul (Bmem_div hmem_klo Bmem_four) hmem_dOverDz2)
        (Bmem_add hmem_spLo (Bmem_mul (Bmem_RatPair_toB b.lam) hmem_dLoC)))
      (Bmem_sq hmem_shZ)
  have hmu_lt : b.muR < lbK_val := B.lt_sound hmu_ltB (Bmem_RatPair_toB b.mu) hmem_lbK
  have hlb_pos : 0 < lbK_val := lt_trans hb.mu_pos hmu_lt
  have htot_pos : 0 < spLo_val + b.lamR * dLoC_val := by
    dsimp [lbK_val] at hlb_pos
    rw [div_pos_iff_of_pos_right (pow_pos hshZ_pos 2)] at hlb_pos
    exact pos_of_mul_pos_right hlb_pos (mul_pos (div_pos hklo_pos (by norm_num))
      hdOverDz2_pos).le
  have hklo_s2 : (klo_val / 4) * (s_real qd) ^ 2 ≤ qd * (1 - qd) := by
    rw [KOde_real_eq hqd0 hqd2, le_div_iff₀ (pow_pos hs_pos 2)] at hklo_le
    linarith only [hklo_le]
  have hd_prod : ((klo_val / 4) * (s_real qd) ^ 2) * ((q1 - q0) ^ 2 * dOverDz2_val) ≤ D_twoPt
    q0 q1 qd := by
    calc ((klo_val / 4) * (s_real qd) ^ 2) * ((q1 - q0) ^ 2 * dOverDz2_val)
        ≤ (qd * (1 - qd)) * ((q1 - q0) ^ 2 * dOverDz2_val) :=
          mul_le_mul_of_nonneg_right hklo_s2 (mul_nonneg (sq_nonneg _) hdOverDz2_pos.le)
      _ = qd * (1 - qd) * (q1 - q0) ^ 2 * dOverDz2_val := by ring
      _ ≤ D_twoPt q0 q1 qd := hD_lo
  calc b.muR * (s_real qd) ^ 2 * (sh_twoPt q0 q1) ^ 2
      ≤ b.muR * (s_real qd) ^ 2 * (shZ_val ^ 2 * (q1 - q0) ^ 2) :=
        mul_le_mul_of_nonneg_left hsh2_le (mul_nonneg hb.mu_pos.le (sq_nonneg _))
    _ ≤ lbK_val * (s_real qd) ^ 2 * (shZ_val ^ 2 * (q1 - q0) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmu_lt.le (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (((klo_val / 4) * (s_real qd) ^ 2) * ((q1 - q0) ^ 2 * dOverDz2_val)) *
        (spLo_val + b.lamR * dLoC_val) := by
        dsimp [lbK_val]
        have hsh_ne : shZ_val ^ 2 ≠ 0 := (pow_pos hshZ_pos 2).ne'
        field_simp [hsh_ne]
    _ ≤ D_twoPt q0 q1 qd * (Spair_twoPt b.alR q0 q1 + b.lamR * D_twoPt q0 q1 qd) :=
        mul_le_mul hd_prod htot_le htot_pos.le hD_nn

theorem reg3c_sound_aux {b : BandSpec} (hb : b.Valid)
    (h3c : C2Cover (checkReg3cLeaf b.al.toB b.mu.toB b.lam.toB)
      pMid pQuad (B.sub B.one delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 1 / 2 ≤ p0 ∧ p0 ≤ 63 / 64 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d := by
  have hdE := BandSpec_dEndpoints hb
  refine C2Cover_sound_exact
    (P := fun q0 q1 qd => 0 < qd → qd ≤ b.dHiR → TwoPtIneqAux b.alR b.muR b.lamR q0 q1 qd)
    h3c ⟨BExact_pMid, BExact_pQuad, BExact_oneSubDelta1, BExact_one, hdE.1, hdE.2.1⟩
    ?_ p0 p1 d
    ⟨by rw [mid_pMid]; exact hp.1, by rw [mid_pQuad]; exact hp.2.1⟩
    ⟨by rw [mid_oneSubDelta1]; exact hp.2.2.1, by rw [mid_one]; exact hp.2.2.2⟩
    ⟨hdE.2.2.1.trans hd.2.1, hd.2.2.trans hdE.2.2.2.1⟩
    hd.1 hd.2.2
  intro p0a p0b p1a p1b dlB dhB tag q0 q1 qd hLeaf hSub hqd0 _hqdHi
  have hp0a_lo : 1 / 2 ≤ p0a.mid := by have := hSub.b0_lo; rwa [mid_pMid] at this
  have hp0b_hi : p0b.mid ≤ 63 / 64 := by have := hSub.b0_hi; rwa [mid_pQuad] at this
  have hp1a_lo : 255 / 256 ≤ p1a.mid := by have := hSub.b1_lo; rwa [mid_oneSubDelta1] at this
  have hp1b_hi : p1b.mid ≤ 1 := by have := hSub.b1_hi; rwa [mid_one] at this
  have hq0_lo : p0a.mid ≤ q0 := hSub.u0_lo
  have hq0_hi : q0 ≤ p0b.mid := hSub.u0_hi
  have hq1_lo : p1a.mid ≤ q1 := hSub.u1_lo
  have hq1_hi : q1 ≤ p1b.mid := hSub.u1_hi
  have hdl_qd : dlB.mid ≤ qd := hSub.u2_lo
  have hqd_dh : qd ≤ dhB.mid := hSub.u2_hi
  have hdh_lt16 : dhB.mid < 1 / 16 := lt_of_le_of_lt hSub.b2_hi hdE.2.2.2.2.1
  have hdh_pos : 0 < dhB.mid := lt_of_lt_of_le hqd0 hqd_dh
  have hqd16 : qd ≤ 1 / 16 := hqd_dh.trans hdh_lt16.le
  have hqd2 : qd ≤ 1 / 2 := hqd16.trans (by norm_num)
  have hdh2 : dhB.mid ≤ 1 / 2 := hdh_lt16.le.trans (by norm_num)
  have hq0_pos : 0 < q0 := by linarith only [hp0a_lo, hq0_lo]
  have hq01 : q0 < q1 := by linarith only [hq0_hi, hp0b_hi, hp1a_lo, hq1_lo]
  have hq1_le1 : q1 ≤ 1 := hq1_hi.trans hp1b_hi
  have hp0b_nn : 0 ≤ p0b.mid := by linarith only [hq0_pos, hq0_hi]
  have hp0b_le1 : p0b.mid ≤ 1 := by linarith only [hp0b_hi]
  have hp1a_nn : 0 ≤ p1a.mid := by linarith only [hp1a_lo]
  have hp1a_le1 : p1a.mid ≤ 1 := by linarith only [hq1_lo, hq1_le1]
  have hD_nn : 0 ≤ D_twoPt q0 q1 qd :=
    D_twoPt_nonneg hq0_pos.le hq01.le hq1_le1 hqd0.le (hqd2.trans (by norm_num))
  have hsh_nn : 0 ≤ sh_twoPt q0 q1 := sh_twoPt_nonneg hq0_pos.le hq01.le hq1_le1
  have hs_pos : 0 < s_real qd := s_real_pos hqd0 hqd2
  have hal_pos : 0 < b.alR := by linarith [hb.al_gt_half]
  have hal1_nn : 0 ≤ 1 - b.alR := by linarith [hb.al_lt_one]
  have hlam_pos : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
  have hmem_p0a := hSub.ex_x0.bmem_mid
  have hmem_p0b := hSub.ex_y0.bmem_mid
  have hmem_p1a := hSub.ex_x1.bmem_mid
  have hmem_p1b := hSub.ex_y1.bmem_mid
  have hmem_dl := hSub.ex_x2.bmem_mid
  have hmem_dh := hSub.ex_y2.bmem_mid
  have hmem_g0 : Bmem (GValEncl p0a p0b) (G_kern q0) :=
    Bmem_GValEncl hmem_p0a hmem_p0b (by linarith only [hp0a_lo]) hp0b_le1 ⟨hq0_lo, hq0_hi⟩
  have hmem_g1 : Bmem (GValEncl p1a p1b) (G_kern q1) :=
    Bmem_GValEncl hmem_p1a hmem_p1b hp1a_nn hp1b_hi ⟨hq1_lo, hq1_hi⟩
  have hmem_sh : Bmem (shEnclNonneg p0a p0b p1a p1b) (sh_twoPt q0 q1) :=
    Bmem_shEnclNonneg hmem_p0a hmem_p0b hmem_p1a hmem_p1b
      ⟨by linarith only [hp0a_lo], hp0b_le1, hp1a_nn, hp1b_hi⟩
      ⟨hq0_lo, hq0_hi⟩ ⟨hq1_lo, hq1_hi⟩
  refine ⟨hD_nn, ?_⟩
  unfold checkReg3cLeaf at hLeaf
  by_cases htag0 : (tag == 0) = true
  · -- Tag 0: Direct monotone / `dOverS2Arb` bound
    rw [ite_eq_left htag0] at hLeaf
    by_cases hcond : band (B.pos dlB) (B.lt p0b p1a) = true
    · rw [ite_eq_left hcond] at hLeaf
      exact reg3cDirectComparison b hb p0a p0b p1a p1b dlB dhB q0 q1 qd hLeaf hSub hqd0 hq0_hi
        hq1_lo hdl_qd hqd_dh hdh_lt16 hdh_pos hqd16 hqd2 hdh2 hq0_pos hq1_le1 hp0b_nn hp0b_le1
        hp1a_nn hp1a_le1 hD_nn hsh_nn hs_pos hal_pos hal1_nn hlam_pos hmem_p0b hmem_p1a hmem_dl
        hmem_dh hmem_g0 hmem_g1 hmem_sh hcond
    · rw [ite_eq_right hcond] at hLeaf; cases hLeaf
  · rw [ite_eq_right htag0] at hLeaf
    by_cases htag1 : (tag == 1) = true
    · -- Tag 1: Symmetric `Kd_real` + `fastCHalf.w0Hi` + `sh / z` bound
      rw [ite_eq_left htag1] at hLeaf
      by_cases hp0b1aB : B.lt p0b p1a = true
      · rw [ite_eq_left hp0b1aB] at hLeaf
        dsimp only at hLeaf
        obtain ⟨hdOverDz2_posB, hrest⟩ := band_eq_true_iff.mp hLeaf
        obtain ⟨hshZ_posB, hmu_ltB⟩ := band_eq_true_iff.mp hrest
        have hp0b_lt_p1a : p0b.mid < p1a.mid := B.lt_sound hp0b1aB hmem_p0b hmem_p1a
        generalize hkdUv_eq : KdAbArb (B.hull (B.sub B.one p1b) (B.sub B.one p1a))
          (B.hull (B.sub B.one p0b) (B.sub B.one p0a)) dhB = kdUv at *
        generalize hkdPq_eq : KdAbArb (B.hull p0a p0b) (B.hull p1a p1b) dhB = kdPq at *
        generalize hdOverDz2_eq : B.sub (B.add (B.mul B.four kdUv.lowerBall) (B.mul B.four
          kdPq.lowerBall))
          (B.div fastCHalf.w0Hi (B.mul (B.sub B.one dhB)
            (B.add (B.sqrtNonneg (B.sub B.one p0b)) (B.sqrtNonneg (B.sub B.one p1b))))) = dOverDz2
              at *
        generalize hspLo_eq : B.add (B.mul b.al.toB (GValEncl p1a p1b).lowerBall)
          (B.mul (B.sub B.one b.al.toB) (GValEncl p0a p0b).lowerBall) = spLo at *
        generalize hdLoC_eq :
          (if B.exactEq dlB B.zero then B.zero
           else B.mul (B.mul dlB (B.sub B.one dlB)) (B.mul (B.sq (B.sub p1a p0b)) dOverDz2)) = dLoC
             at *
        generalize hshZ1_eq : B.div (shEnclNonneg p0a p0b p1a p1b).upperBall (B.sub p1a p0b) =
          shZ1_raw at *
        generalize hshZ2_eq : B.add
          (B.sub (B.div B.one (B.mul cL (B.add (B.sqrtNonneg (B.sub B.one p0b)) (B.sqrtNonneg
            (B.sub B.one p1b)))))
                 (B.div B.one (B.mul cL (B.add (B.sqrtNonneg p0b) (B.sqrtNonneg p1b)))))
          (B.sub B.one (B.div (GDerivPt (B.sub B.one p0a)).lowerBall fourL)) = shZ2_raw at *
        generalize hshZ_eq : B.min shZ1_raw.upperBall shZ2_raw.upperBall = shZ at *
        generalize hlbK_eq : B.div (B.mul (B.mul (B.div (KOdeArb dlB) B.four) dOverDz2)
          (B.add spLo (B.mul b.lam.toB dLoC))) (B.sq shZ) = lbK at *
        -- Extract `.ok = true` flags
        have hok_add_kd : (B.add (B.mul B.four kdUv.lowerBall) (B.mul B.four kdPq.lowerBall)).ok =
          true := by
          have h1 := B.ok_pos hdOverDz2_posB
          rw [← hdOverDz2_eq, B.ok_sub] at h1; exact (band_eq_true_iff.mp h1).1
        have hok_kdUv : kdUv.ok = true := by
          have h1 := hok_add_kd; rw [B.ok_add] at h1
          have h2 := (B.ok_mul (band_eq_true_iff.mp h1).1).2
          rwa [B.ok_lowerBall] at h2
        have hok_kdPq : kdPq.ok = true := by
          have h1 := hok_add_kd; rw [B.ok_add] at h1
          have h2 := (B.ok_mul (band_eq_true_iff.mp h1).2).2
          rwa [B.ok_lowerBall] at h2
        have hok_shZ_min : (B.min shZ1_raw.upperBall shZ2_raw.upperBall).ok = true := by
          rw [hshZ_eq]; exact B.ok_pos hshZ_posB
        have hok_shZ1 : shZ1_raw.ok = true := by
          have h1 := hok_shZ_min; rw [B.ok_min] at h1
          have h2 := (band_eq_true_iff.mp h1).1; rwa [B.ok_upperBall] at h2
        have hok_shEncl : (shEnclNonneg p0a p0b p1a p1b).ok = true := by
          have h1 := hok_shZ1; rw [← hshZ1_eq] at h1
          have h2 := (B.ok_div h1).1; rwa [B.ok_upperBall] at h2
        have hok_shZ2 : shZ2_raw.ok = true := by
          have h1 := hok_shZ_min; rw [B.ok_min] at h1
          have h2 := (band_eq_true_iff.mp h1).2; rwa [B.ok_upperBall] at h2
        have hok_gpU : (GDerivPt (B.sub B.one p0a)).ok = true := by
          have ha := hok_shZ2; rw [← hshZ2_eq, B.ok_add] at ha
          have h1 := (band_eq_true_iff.mp ha).2; rw [B.ok_sub] at h1
          have h2 := (B.ok_div (band_eq_true_iff.mp h1).2).1
          rwa [B.ok_lowerBall] at h2
        have hok_spLo : spLo.ok = true := by
          have h1 := (B.ok_lt hmu_ltB).2; rw [← hlbK_eq] at h1
          have h2 := (B.ok_mul (B.ok_div h1).1).2
          rw [B.ok_add] at h2; exact (band_eq_true_iff.mp h2).1
        have hok_g1 : (GValEncl p1a p1b).ok = true := by
          have ha := hok_spLo; rw [← hspLo_eq, B.ok_add] at ha
          have h2 := (B.ok_mul (band_eq_true_iff.mp ha).1).2
          rwa [B.ok_lowerBall] at h2
        have hok_g0 : (GValEncl p0a p0b).ok = true := by
          have ha := hok_spLo; rw [← hspLo_eq, B.ok_add] at ha
          have h2 := (B.ok_mul (band_eq_true_iff.mp ha).2).2
          rwa [B.ok_lowerBall] at h2
        -- Enclosures of `kdUv`, `kdPq`, `dOverDz2`
        have hmem_kdUv : Bmem kdUv (Kd_real dhB.mid (1 - q1) (1 - q0)) := by
          rw [← hkdUv_eq]
          exact Bmem_KdAbArb
            (Bmem_hull (Bmem_sub Bmem_one hmem_p1b) (Bmem_sub Bmem_one hmem_p1a)
              ⟨le_trans (min_le_left _ _) (by linarith only [hq1_hi]),
               le_trans (by linarith only [hq1_lo]) (le_max_right _ _)⟩)
            (Bmem_hull (Bmem_sub Bmem_one hmem_p0b) (Bmem_sub Bmem_one hmem_p0a)
              ⟨le_trans (min_le_left _ _) (by linarith only [hq0_hi]),
               le_trans (by linarith only [hq0_lo]) (le_max_right _ _)⟩)
            hmem_dh (by linarith only [hq1_le1]) (by linarith only [hq01])
            (by linarith only [hq0_pos]) hdh_pos.le hdh2
        have hmem_kdPq : Bmem kdPq (Kd_real dhB.mid q0 q1) := by
          rw [← hkdPq_eq]
          exact Bmem_KdAbArb
            (Bmem_hull hmem_p0a hmem_p0b
              ⟨le_trans (min_le_left _ _) hq0_lo, le_trans hq0_hi (le_max_right _ _)⟩)
            (Bmem_hull hmem_p1a hmem_p1b
              ⟨le_trans (min_le_left _ _) hq1_lo, le_trans hq1_hi (le_max_right _ _)⟩)
            hmem_dh hq0_pos.le hq01.le hq1_le1 hdh_pos.le hdh2
        obtain ⟨hw0_pos, hw0_bd⟩ := fastCHalf_props
        set dOverDz2_val := (4 * kdUv.lbOf + 4 * kdPq.lbOf) -
          fastCHalf.w0Hi.ubOf / ((1 - dhB.mid) * (Real.sqrt (1 - p0b.mid) + Real.sqrt (1 -
            p1b.mid)))
        have hmem_dOverDz2 : Bmem dOverDz2 dOverDz2_val := by
          rw [← hdOverDz2_eq]
          exact Bmem_sub
            (Bmem_add (Bmem_mul Bmem_four (Bmem_lowerBall_lbOf _))
              (Bmem_mul Bmem_four (Bmem_lowerBall_lbOf _)))
            (Bmem_div (Bmem_ubOf _)
              (Bmem_mul (Bmem_sub Bmem_one hmem_dh)
                (Bmem_add (Bmem_sqrtNonneg (Bmem_sub Bmem_one hmem_p0b))
                  (Bmem_sqrtNonneg (Bmem_sub Bmem_one hmem_p1b)))))
        have hdOverDz2_pos : 0 < dOverDz2_val := B.pos_sound hdOverDz2_posB hmem_dOverDz2
        have hD_lo : qd * (1 - qd) * (q1 - q0) ^ 2 * dOverDz2_val ≤ D_twoPt q0 q1 qd :=
          reg3c_D_symm_lower hq0_pos hq01 hq1_le1 hqd0 hqd_dh hdh_lt16
            (by linarith only [hp0b_hi]) (by linarith only [hq0_hi])
            (by linarith only [hp0a_lo, hq0_lo])
            (by linarith only [hp1b_hi]) (by linarith only [hq1_hi])
            (lbOf_le_of_ok hmem_kdUv hok_kdUv) (lbOf_le_of_ok hmem_kdPq hok_kdPq)
            hw0_pos hw0_bd
        exact reg3cSymmetricComparison b hb p0a p0b p1a p1b dlB dhB q0 q1 qd hSub hqd0 hp0a_lo
          hp0b_hi hq0_lo hq0_hi hq1_lo hq1_hi hdl_qd hqd16 hqd2 hq0_pos hq01 hq1_le1 hD_nn hsh_nn
          hs_pos hal_pos hal1_nn hlam_pos hmem_p0a hmem_p0b hmem_p1a hmem_p1b hmem_dl hmem_g0
          hmem_g1 hmem_sh hp0b_lt_p1a dOverDz2 spLo hspLo_eq dLoC hdLoC_eq shZ1_raw
          hshZ1_eq shZ2_raw hshZ2_eq shZ hshZ_eq hshZ_posB lbK hlbK_eq hmu_ltB hok_shZ1 hok_shEncl
          hok_shZ2 hok_gpU hok_g1 hok_g0 dOverDz2_val hmem_dOverDz2 hdOverDz2_pos hD_lo
      · rw [ite_eq_right hp0b1aB] at hLeaf; cases hLeaf
    · rw [ite_eq_right htag1] at hLeaf; cases hLeaf

end YuHalf.Check2
