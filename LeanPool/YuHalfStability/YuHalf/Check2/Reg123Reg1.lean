/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Ball
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Analytic

/-!
# `YuHalf.Check2.Reg123_Reg1`: Soundness of Check 2 Region 1 (`0 ≤ p₀ ≤ p₁ ≤ 1/256`)
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

theorem checkReg1_sound_aux {b : BandSpec} (hb : b.Valid)
    (h1 : checkReg1 b.al.toB b.mu.toB = true)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1 / 256) :
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d := by
  have hd16 : d ≤ 1 / 16 := hd.2.trans (hb.dHi_le_max.trans (by norm_num))
  have hd2 : d ≤ 1 / 2 := hd16.trans (by norm_num)
  have hp1_le1 : p1 ≤ 1 := hp.2.2.trans (by norm_num)
  have hD_nn : 0 ≤ DTwoPt p0 p1 d :=
    D_twoPt_nonneg hp.1 hp.2.1 hp1_le1 hd.1.le (hd2.trans (by norm_num))
  rcases hp.2.1.eq_or_lt with rfl | hp01
  · exact twoPtIneq_diag b.alR b.muR b.lamR p0 d
  · refine ⟨hD_nn, ?_⟩
    set z := p1 - p0
    have hz : 0 < z := sub_pos.mpr hp01
    have hp1_pos : 0 < p1 := lt_of_le_of_lt hp.1 hp01
    set t0 := Real.sqrt p1
    have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr hp1_pos
    have ht0_sq : t0 ^ 2 = p1 := Real.sq_sqrt hp1_pos.le
    have ht0_le : t0 ≤ 1 / 16 := by
      have : Real.sqrt p1 ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [hp.2.2])
      rwa [Real.sqrt_sq (by norm_num)] at this
    obtain ⟨hw0_pos, hphi1_pos, hpsi_pos, _, hfourL_psi, _, hw0_bd, _, hphi1_bd, hpsi_bd, _, _⟩ :=
      fastCD0_props
    set w0_lo := fastCD0.w0Lo.lbOf
    set phi1_hi := fastCD0.phi1Hi.ubOf
    set psi_hi := fastCD0.psiHi.ubOf
    -- 1. Lower bound on `D_twoPt p0 p1 d`
    have hD_lo : (1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0) ≤ DTwoPt p0 p1 d := by
      apply D_twoPt_ge_of_neg_d2_ge hp.1 hp01 hp1_le1 hd.1.le (hd2.trans (by norm_num))
      intro w hw
      have hw0 : 0 < w := lt_of_le_of_lt hp.1 hw.1
      set tw := Real.sqrt w
      have htw_pos : 0 < tw := Real.sqrt_pos.mpr hw0
      have htw_lt : tw < t0 := Real.sqrt_lt_sqrt hw0.le hw.2
      have htw_sq : tw ^ 2 = w := Real.sq_sqrt hw0.le
      have htw_34 : tw ≤ 3 / 4 := (htw_lt.le.trans ht0_le).trans (by norm_num)
      have hd2_eq := (G_deriv_corner_zero htw_pos htw_34).2.1
      rw [htw_sq] at hd2_eq
      rw [hd2_eq]
      have hw0_tw : w0_lo ≤ w0Kern tw := hw0_bd tw ⟨htw_pos.le, htw_lt.le.trans ht0_le⟩
      calc w0_lo / t0 ≤ w0_lo / tw :=
            div_le_div_of_nonneg_left hw0_pos.le htw_pos htw_lt.le
        _ ≤ w0Kern tw / tw := div_le_div_of_nonneg_right hw0_tw htw_pos.le
    -- 2. Lower bound on `Spair_twoPt + lam * D_twoPt`
    have hal_pos : 0 < b.alR := by linarith [hb.al_gt_half]
    have hal1_nn : 0 ≤ 1 - b.alR := by linarith [hb.al_lt_one]
    have hlam_nn : 0 ≤ b.lamR := by linarith [hb.mu_pos, hb.mu_lt_lam]
    have hG1_lo : t0 ^ 2 * (4 * cLReal - (1 / 16) * psi_hi) ≤ GKern p1 := by
      rw [← ht0_sq, G_kern_corner_zero ht0_pos.le (ht0_le.trans (by norm_num))]
      have hpsi_t0 : psiKern t0 ≤ psi_hi := hpsi_bd t0 ⟨ht0_pos.le, ht0_le⟩
      have hmul : t0 * psiKern t0 ≤ (1 / 16) * psi_hi := by
        calc t0 * psiKern t0 ≤ t0 * psi_hi := mul_le_mul_of_nonneg_left hpsi_t0 ht0_pos.le
          _ ≤ (1 / 16) * psi_hi := mul_le_mul_of_nonneg_right ht0_le hpsi_pos.le
      have : 4 * cLReal * t0 ^ 2 - t0 ^ 3 * psiKern t0 =
          t0 ^ 2 * (4 * cLReal - t0 * psiKern t0) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t0)
    have hSp_lo : b.alR * t0 ^ 2 * (4 * cLReal - (1 / 16) * psi_hi) ≤
        SpairTwoPt b.alR p0 p1 + b.lamR * DTwoPt p0 p1 d := by
      unfold SpairTwoPt
      have hg0_nn := G_kern_nonneg hp.1 (hp.2.1.trans hp1_le1)
      have h1_term : b.alR * (t0 ^ 2 * (4 * cLReal - (1 / 16) * psi_hi)) ≤ b.alR * GKern p1 :=
        mul_le_mul_of_nonneg_left hG1_lo hal_pos.le
      nlinarith [mul_nonneg hal1_nn hg0_nn, mul_nonneg hlam_nn hD_nn]
    -- 3. Upper bound on `sh_twoPt p0 p1`
    have hsh_nn : 0 ≤ shTwoPt p0 p1 := sh_twoPt_nonneg hp.1 hp.2.1 hp1_le1
    have hsh_hi : shTwoPt p0 p1 ≤ (t0 * phi1_hi / (4 * cLReal)) * z := by
      have hsub : Set.Icc p0 p1 ⊆ Set.Icc 0 1 := fun x hx => ⟨hp.1.trans hx.1, hx.2.trans hp1_le1⟩
      obtain ⟨w, hw, heq⟩ := mvt_hasDerivAt_Ioo hp01 (fSh_real_continuousOn.mono hsub)
        (fun x hx => fSh_real_hasDerivAt (lt_of_le_of_lt hp.1 hx.1) (lt_of_lt_of_le hx.2 hp1_le1))
      unfold shTwoPt
      rw [heq]
      have hw0 : 0 < w := lt_of_le_of_lt hp.1 hw.1
      set tw := Real.sqrt w
      have htw_pos : 0 < tw := Real.sqrt_pos.mpr hw0
      have htw_lt : tw < t0 := Real.sqrt_lt_sqrt hw0.le hw.2
      have htw_sq : tw ^ 2 = w := Real.sq_sqrt hw0.le
      have hd1_eq := (G_deriv_corner_zero htw_pos ((htw_lt.le.trans ht0_le).trans (by norm_num))).1
      rw [htw_sq] at hd1_eq
      have hder_eq : 1 - deriv GKern w / (4 * cLReal) = tw * phi1Kern tw / (4 * cLReal) := by
        rw [hd1_eq]; have hcL_ne : cLReal ≠ 0 := cL_real_pos.ne'; field_simp [hcL_ne]; ring
      rw [hder_eq]
      have hphi_tw : phi1Kern tw ≤ phi1_hi := hphi1_bd tw ⟨htw_pos.le, htw_lt.le.trans ht0_le⟩
      have hnum_le : tw * phi1Kern tw ≤ t0 * phi1_hi := by
        calc tw * phi1Kern tw ≤ tw * phi1_hi := mul_le_mul_of_nonneg_left hphi_tw htw_pos.le
          _ ≤ t0 * phi1_hi := mul_le_mul_of_nonneg_right htw_lt.le hphi1_pos.le
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnum_le four_cL_real_pos.le) hz.le
    have hsh2_hi : (shTwoPt p0 p1) ^ 2 ≤
        (phi1_hi ^ 2 * (1 / 16) / (16 * cLReal ^ 2)) * t0 * z ^ 2 := by
      have hsq1 : (shTwoPt p0 p1) ^ 2 ≤ ((t0 * phi1_hi / (4 * cLReal)) * z) ^ 2 :=
        pow_le_pow_left₀ hsh_nn hsh_hi 2
      have ht0_sq_le : t0 ^ 2 ≤ t0 * (1 / 16) := by nlinarith
      calc (shTwoPt p0 p1) ^ 2 ≤ ((t0 * phi1_hi / (4 * cLReal)) * z) ^ 2 := hsq1
        _ = (phi1_hi ^ 2 / (16 * cLReal ^ 2) * z ^ 2) * t0 ^ 2 := by ring
        _ ≤ (phi1_hi ^ 2 / (16 * cLReal ^ 2) * z ^ 2) * (t0 * (1 / 16)) :=
          mul_le_mul_of_nonneg_left ht0_sq_le (by positivity)
        _ = (phi1_hi ^ 2 * (1 / 16) / (16 * cLReal ^ 2)) * t0 * z ^ 2 := by ring
    -- 4. Upper bound on `(s_real d)^2` from `KOde_real d ≥ 1`
    have hs_pos : 0 < sReal d := s_real_pos hd.1 hd2
    have hs2_le : (sReal d) ^ 2 ≤ 4 * d * (1 - d) := by
      have hk := KOde_ge_one hd.1.le hd16
      rw [KOde_real_eq hd.1 hd2, le_div_iff₀ (pow_pos hs_pos 2), one_mul] at hk
      exact hk
    -- 5. Connect `checkReg1` certified comparison
    set num_val := (2 * w0_lo * (b.alR * cLReal ^ 2)) * (4 * cLReal - (1 / 16) * psi_hi)
    set lb00_val := (num_val / phi1_hi ^ 2) / (1 / 16)
    have hmem_num : Bmem (B.mul (B.mul (B.mul B.two fastCD0.w0Lo) (B.mul b.al.toB (B.sq cL)))
        (B.sub fourL (B.mul t1Corner fastCD0.psiHi))) num_val :=
      Bmem_mul (Bmem_mul (Bmem_mul Bmem_two (Bmem_lbOf _))
        (Bmem_mul (Bmem_RatPair_toB b.al) (Bmem_sq Bmem_cL)))
        (Bmem_sub (Bmem_mul Bmem_four Bmem_cL)
          (Bmem_mul (by simpa [t1Corner] using Bmem_ofRat 1 16) (Bmem_ubOf _)))
    have hmem_lb00 : Bmem (B.div (B.div
        (B.mul (B.mul (B.mul B.two fastCD0.w0Lo) (B.mul b.al.toB (B.sq cL)))
          (B.sub fourL (B.mul t1Corner fastCD0.psiHi)))
        (B.sq fastCD0.phi1Hi)) t1Corner) lb00_val :=
      Bmem_div (Bmem_div hmem_num (Bmem_sq (Bmem_ubOf _)))
        (by simpa [t1Corner] using Bmem_ofRat 1 16)
    have hmu_lt : b.muR < lb00_val := by
      unfold checkReg1 at h1
      exact B.lt_sound h1 (Bmem_RatPair_toB b.mu) hmem_lb00
    -- 6. Combine bounds
    have hd1_pos : 0 < 1 - d := by linarith
    have hprod_lo : ((1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0)) *
        (b.alR * t0 ^ 2 * (4 * cLReal - (1 / 16) * psi_hi)) ≤
        DTwoPt p0 p1 d * (SpairTwoPt b.alR p0 p1 + b.lamR * DTwoPt p0 p1 d) :=
      mul_le_mul hD_lo hSp_lo (by positivity) hD_nn
    have hprod_eq : lb00_val * (4 * d * (1 - d)) *
        ((phi1_hi ^ 2 * (1 / 16) / (16 * cLReal ^ 2)) * t0 * z ^ 2) =
        ((1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0)) *
        (b.alR * t0 ^ 2 * (4 * cLReal - (1 / 16) * psi_hi)) := by
      dsimp [lb00_val, num_val]
      have hcL_ne : cLReal ≠ 0 := cL_real_pos.ne'
      have hp_ne : phi1_hi ≠ 0 := hphi1_pos.ne'
      have ht_ne : t0 ≠ 0 := ht0_pos.ne'
      field_simp [hcL_ne, hp_ne, ht_ne]
      ring
    calc b.muR * (sReal d) ^ 2 * (shTwoPt p0 p1) ^ 2
        ≤ lb00_val * (sReal d) ^ 2 * (shTwoPt p0 p1) ^ 2 := by
          gcongr
      _ ≤ lb00_val * (4 * d * (1 - d)) *
          ((phi1_hi ^ 2 * (1 / 16) / (16 * cLReal ^ 2)) * t0 * z ^ 2) := by
          have hlb_pos : 0 ≤ lb00_val := le_trans hb.mu_pos.le hmu_lt.le
          have h4d_nn : 0 ≤ 4 * d * (1 - d) := mul_nonneg (mul_nonneg (by norm_num) hd.1.le)
            hd1_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hs2_le hlb_pos) hsh2_hi
            (sq_nonneg _) (mul_nonneg hlb_pos h4d_nn)
      _ = ((1 / 2) * d * (1 - d) * z ^ 2 * (w0_lo / t0)) *
          (b.alR * t0 ^ 2 * (4 * cLReal - (1 / 16) * psi_hi)) := hprod_eq
      _ ≤ DTwoPt p0 p1 d * (SpairTwoPt b.alR p0 p1 + b.lamR * DTwoPt p0 p1 d) := hprod_lo

end YuHalf.Check2
