/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Reg3c

/-!
# `YuHalf.Check2.Reg123_Reg2`: Soundness of Check 2 Region 2 (`63/64 ≤ p₀ ≤ p₁ ≤ 1`)
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-! ## Pure-`ℝ` Polar Inequalities for Method A (`t₀ ≤ 1/64`) and Method B (`t₀ > 0`) -/

/-- Method A shift upper bound on `0 ≤ r < 1`, `0 < t0 ≤ 1/64` (singularity-free at `p = 1`). -/
private theorem reg2_sh_methodA {r t0 cq_lo : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0_pos : 0 < t0) (ht0_le : t0 ≤ 1 / 64)
    (hcq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), cq_lo ≤ cq_kern t) :
    cL_real * sh_twoPt (1 - t0 ^ 2) (1 - r ^ 2 * t0 ^ 2) ≤
      t0 * (1 - r) * (1 - (cq_lo / 2) * t0 * (1 + r)) := by
  set Φ : ℝ → ℝ := fun t =>
    cL_real * (1 - t ^ 2) + (1 - Real.sqrt (1 - t ^ 2)) + G_kern (t ^ 2) / 4 - (cq_lo / 2) * t ^ 2
  have hΦ_eq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Φ t = cL_real * fSh_real (1 - t ^ 2) + t - (cq_lo / 2) * t ^ 2 := by
    intro t ht0 _ht1
    dsimp [Φ]
    unfold fSh_real
    rw [G_kern_one_sub (t ^ 2)]
    have hb : b_kern (t ^ 2) = 2 * (t + Real.sqrt (1 - t ^ 2) - 1) := by
      unfold b_kern; rw [Real.sqrt_sq ht0]
    rw [hb]
    have hcL_ne : cL_real ≠ 0 := cL_real_pos.ne'
    field_simp [hcL_ne]; ring
  have hrt_lt : r * t0 < t0 := by nlinarith
  have hrt_nn : 0 ≤ r * t0 := mul_nonneg hr0 ht0_pos.le
  have ht0_1 : t0 ≤ 1 := ht0_le.trans (by norm_num)
  have hcont : ContinuousOn Φ (Set.Icc (r * t0) t0) := by
    dsimp [Φ]
    have hc_G : ContinuousOn (fun t : ℝ => G_kern (t ^ 2)) (Set.Icc (r * t0) t0) :=
      G_kern_continuousOn.comp (continuousOn_pow 2)
        (fun t ht => ⟨sq_nonneg t, by nlinarith [ht.1, ht.2, hrt_nn, ht0_1]⟩)
    exact (((continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))).add
      (continuousOn_const.sub (Real.continuous_sqrt.continuousOn.comp
        (continuousOn_const.sub (continuousOn_pow 2)) (fun _ _ => Set.mem_univ _)))).add
      (hc_G.div_const 4)).sub (continuousOn_const.mul (continuousOn_pow 2))
  obtain ⟨ξ, hξ, hmvt⟩ := mvt_hasDerivAt_Ioo hrt_lt hcont
    (f' := fun t => t * (cq_kern t - cq_lo))
    (fun t ht => by
      have ht_pos : 0 < t := lt_of_le_of_lt hrt_nn ht.1
      have ht_34 : t ≤ 3 / 4 := (ht.2.le.trans ht0_le).trans (by norm_num)
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have ht2_lt1 : t ^ 2 < 1 := by nlinarith only [ht_pos, ht_34]
      have h1mt2_pos : 0 < 1 - t ^ 2 := by linarith only [ht2_lt1]
      have hd1 : HasDerivAt (fun x : ℝ => cL_real * (1 - x ^ 2)) (-2 * cL_real * t) t :=
        (((hasDerivAt_pow 2 t).const_sub 1).const_mul cL_real).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ => 1 - Real.sqrt (1 - x ^ 2))
          (t / Real.sqrt (1 - t ^ 2)) t := by
        have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t :=
          ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
        have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ((fun x : ℝ => 1 - x ^ 2) t)))
            ((fun x : ℝ => 1 - x ^ 2) t) := Real.hasDerivAt_sqrt h1mt2_pos.ne'
        have hc := hsqrt.comp t hinner
        exact ((hasDerivAt_const t (1 : ℝ)).sub hc).congr_deriv (by
          dsimp only
          have hs_ne : (Real.sqrt (1 - t ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr h1mt2_pos).ne'
          field_simp [hs_ne]; ring)
      have hd3 : HasDerivAt (fun x : ℝ => G_kern (x ^ 2) / 4)
          (2 * cL_real * t - t ^ 2 * phi1_kern t / 2) t := by
        have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t :=
          (hasDerivAt_pow 2 t).congr_deriv (by ring)
        have hc : HasDerivAt (fun x : ℝ => G_kern (x ^ 2)) (deriv G_kern (t ^ 2) * (2 * t)) t :=
          HasDerivAt.comp (h := fun x : ℝ => x ^ 2) t (G_kern_hasDerivAt ht2_pos ht2_lt1) hp2
        exact (hc.div_const 4).congr_deriv (by
          rw [(G_deriv_corner_zero ht_pos ht_34).1]; ring)
      have hd4 : HasDerivAt (fun x : ℝ => (cq_lo / 2) * x ^ 2) (cq_lo * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (cq_lo / 2)).congr_deriv (by ring)
      have htot : HasDerivAt Φ
          (((-2 * cL_real * t + t / Real.sqrt (1 - t ^ 2)) +
            (2 * cL_real * t - t ^ 2 * phi1_kern t / 2)) - cq_lo * t) t :=
        ((hd1.add hd2).add hd3).sub hd4
      exact htot.congr_deriv (by unfold cq_kern; ring))
  have hξ_pos : 0 ≤ ξ := hrt_nn.trans hξ.1.le
  have hcq_ξ : 0 ≤ cq_kern ξ - cq_lo :=
    sub_nonneg.mpr (hcq ξ ⟨hξ_pos, hξ.2.le.trans ht0_le⟩)
  have hdiff_nn : 0 ≤ Φ t0 - Φ (r * t0) := by
    rw [hmvt]
    exact mul_nonneg (mul_nonneg hξ_pos hcq_ξ) (sub_nonneg.mpr hrt_lt.le)
  rw [hΦ_eq t0 ht0_pos.le ht0_1, hΦ_eq (r * t0) hrt_nn (hrt_lt.le.trans ht0_1)] at hdiff_nn
  have hrt2 : (r * t0) ^ 2 = r ^ 2 * t0 ^ 2 := by ring
  rw [hrt2] at hdiff_nn
  unfold sh_twoPt
  linarith [show t0 - r * t0 - ((cq_lo / 2) * t0 ^ 2 - (cq_lo / 2) * (r ^ 2 * t0 ^ 2)) =
    t0 * (1 - r) * (1 - (cq_lo / 2) * t0 * (1 + r)) by ring]

/-- Method A lower bounds on `D_twoPt` and `D_twoPt / (4 t0)` on `0 ≤ r < 1`, `0 < t0 ≤ 1/64`. -/
private theorem reg2_D_methodA {r t0 d dh w0_hi : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0_pos : 0 < t0) (ht0_le : t0 ≤ 1 / 64)
    (hd0 : 0 < d) (hd_dh : d ≤ dh) (hdh : dh < 1 / 16)
    (hw0_pos : 0 < w0_hi)
    (hw0 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), w0_kern t ≤ w0_hi) :
    let p0 := 1 - t0 ^ 2
    let p1 := 1 - r ^ 2 * t0 ^ 2
    d * (1 - d) * t0 * (1 - r) ^ 2 *
      (4 * (1 + r) ^ 2 * Kd_real dh (r ^ 2) 1 - w0_hi * t0 ^ 2 * (1 + r) / (1 - dh)) ≤
      D_twoPt p0 p1 d ∧
    d * (1 - d) * (1 - r ^ 2) ^ 2 * Kd_real dh (r ^ 2) 1 -
      w0_hi * dh * t0 ^ 2 * (1 + r) * (1 - r) ^ 2 / 4 ≤
      D_twoPt p0 p1 d / (4 * t0) := by
  set p0 := 1 - t0 ^ 2
  set p1 := 1 - r ^ 2 * t0 ^ 2
  set z := p1 - p0
  have hdh2 : dh ≤ 1 / 2 := by linarith
  have hd2 : d ≤ 1 / 2 := hd_dh.trans hdh2
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith only [hr0, hr1]
  have ht02_pos : 0 < t0 ^ 2 := sq_pos_of_pos ht0_pos
  have hp0_pos : 0 < p0 := by dsimp [p0]; nlinarith only [ht0_pos, ht0_le]
  have hp01 : p0 < p1 := by dsimp [p0, p1]; nlinarith only [hr2_lt1, ht02_pos]
  have hp1_le1 : p1 ≤ 1 := by
    dsimp [p1]
    linarith [sq_nonneg (r * t0), show r ^ 2 * t0 ^ 2 = (r * t0) ^ 2 by ring]
  have hz_eq : z = t0 ^ 2 * (1 - r ^ 2) := by dsimp [z, p0, p1]; ring
  have hsym := D_twoPt_symm_kd_eq hp0_pos.le hp01 hp1_le1 hd0 hd2
  have e1 : 1 - p1 = r ^ 2 * t0 ^ 2 := by dsimp [p1]; ring
  have e0 : 1 - p0 = t0 ^ 2 := by dsimp [p0]; ring
  change D_twoPt p0 p1 d =
    4 * d * (1 - d) * z ^ 2 * (Kd_real d (1 - p1) (1 - p0) + Kd_real d p0 p1) -
    D_twoPt (1 - p1) (1 - p0) d at hsym
  rw [e1, e0, Kd_real_homog hd0.le hd2 hr0 ht0_pos] at hsym
  have hkd_pq_pos : 0 < Kd_real d p0 p1 :=
    Kd_real_pos hd0 hd2 hp0_pos.le hp01.le (hp0_pos.trans hp01)
  have hkd_r_anti : Kd_real dh (r ^ 2) 1 ≤ Kd_real d (r ^ 2) 1 :=
    Kd_real_anti_d hd0 hd_dh hdh2 (sq_nonneg r) hr2_lt1.le one_pos
  have hmir : D_twoPt (r ^ 2 * t0 ^ 2) (t0 ^ 2) d ≤ w0_hi * d * z ^ 2 / (t0 * (1 + r)) := by
    have h := D_twoPt_le_of_neg_d2_le_div_sqrt (a := r ^ 2 * t0 ^ 2) (b := t0 ^ 2)
      (by positivity) (by nlinarith only [hr2_lt1, ht02_pos])
      (by nlinarith only [ht0_pos, ht0_le]) hd0.le hd2 hw0_pos.le (fun w hw => by
        have hw_pos : 0 < w := lt_of_le_of_lt (by positivity) hw.1
        set tw := Real.sqrt w
        have htw_pos : 0 < tw := Real.sqrt_pos.mpr hw_pos
        have htw_sq : tw ^ 2 = w := Real.sq_sqrt hw_pos.le
        have htw_le : tw ≤ t0 := by
          rw [← Real.sqrt_sq ht0_pos.le]; exact Real.sqrt_le_sqrt hw.2.le
        have hd2_eq := (G_deriv_corner_zero htw_pos ((htw_le.trans ht0_le).trans (by norm_num))).2.1
        rw [htw_sq] at hd2_eq; rw [hd2_eq]
        exact div_le_div_of_nonneg_right (hw0 tw ⟨htw_pos.le, htw_le.trans ht0_le⟩) htw_pos.le)
    have hsq1 : Real.sqrt (t0 ^ 2) = t0 := Real.sqrt_sq ht0_pos.le
    have hsq2 : Real.sqrt (r ^ 2 * t0 ^ 2) = r * t0 := by
      have : r ^ 2 * t0 ^ 2 = (r * t0) ^ 2 := by ring
      rw [this, Real.sqrt_sq (mul_nonneg hr0 ht0_pos.le)]
    have hdiff : t0 ^ 2 - r ^ 2 * t0 ^ 2 = z := by rw [hz_eq]; ring
    rw [hsq1, hsq2, hdiff] at h
    have hsum : t0 + r * t0 = t0 * (1 + r) := by ring
    rwa [hsum] at h
  have h1mdh_pos : 0 < 1 - dh := by linarith
  have h1md_pos : 0 < 1 - d := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have hD_ge_base :
      4 * d * (1 - d) * t0 * (1 - r ^ 2) ^ 2 * Kd_real dh (r ^ 2) 1 -
      w0_hi * d * t0 ^ 3 * (1 - r) ^ 2 * (1 + r) ≤ D_twoPt p0 p1 d := by
    have ht1 : 4 * d * (1 - d) * t0 * (1 - r ^ 2) ^ 2 * Kd_real dh (r ^ 2) 1 ≤
        4 * d * (1 - d) * z ^ 2 * (Kd_real d (r ^ 2) 1 / t0 ^ 3 + Kd_real d p0 p1) := by
      have hsub1 : Kd_real dh (r ^ 2) 1 / t0 ^ 3 ≤ Kd_real d (r ^ 2) 1 / t0 ^ 3 + Kd_real d p0 p1
        := by
        linarith [div_le_div_of_nonneg_right hkd_r_anti (pow_pos ht0_pos 3).le]
      calc 4 * d * (1 - d) * t0 * (1 - r ^ 2) ^ 2 * Kd_real dh (r ^ 2) 1
          = 4 * d * (1 - d) * z ^ 2 * (Kd_real dh (r ^ 2) 1 / t0 ^ 3) := by
            rw [hz_eq]; have ht_ne := ht0_pos.ne'; field_simp [ht_ne]
        _ ≤ 4 * d * (1 - d) * z ^ 2 * (Kd_real d (r ^ 2) 1 / t0 ^ 3 + Kd_real d p0 p1) :=
            mul_le_mul_of_nonneg_left hsub1
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0.le) h1md_pos.le) (sq_nonneg _))
    have ht2 : w0_hi * d * z ^ 2 / (t0 * (1 + r)) = w0_hi * d * t0 ^ 3 * (1 - r) ^ 2 * (1 + r) := by
      rw [hz_eq]
      have ht_ne := ht0_pos.ne'
      have hr_ne := h1pr_pos.ne'
      field_simp [ht_ne, hr_ne]; ring
    linarith [hsym, ht1, hmir, ht2]
  constructor
  · -- Part 1: `d * (1 - d) * t0 * (1 - r)^2 * dFac1 ≤ D_twoPt`
    have h1md_ge : 1 - dh ≤ 1 - d := by linarith
    have hrem : w0_hi * d * t0 ^ 3 * (1 - r) ^ 2 * (1 + r) ≤
        d * (1 - d) * t0 * (1 - r) ^ 2 * (w0_hi * t0 ^ 2 * (1 + r) / (1 - dh)) := by
      have hdiv : w0_hi * t0 ^ 2 * (1 + r) / (1 - d) ≤ w0_hi * t0 ^ 2 * (1 + r) / (1 - dh) :=
        div_le_div_of_nonneg_left (by positivity) h1mdh_pos h1md_ge
      calc w0_hi * d * t0 ^ 3 * (1 - r) ^ 2 * (1 + r)
          = d * (1 - d) * t0 * (1 - r) ^ 2 * (w0_hi * t0 ^ 2 * (1 + r) / (1 - d)) := by
            have hd_ne := h1md_pos.ne'; field_simp [hd_ne]
        _ ≤ d * (1 - d) * t0 * (1 - r) ^ 2 * (w0_hi * t0 ^ 2 * (1 + r) / (1 - dh)) :=
            mul_le_mul_of_nonneg_left hdiv
              (mul_nonneg (mul_nonneg (mul_nonneg hd0.le h1md_pos.le) ht0_pos.le) (sq_nonneg _))
    have hid : d * (1 - d) * t0 * (1 - r) ^ 2 * (4 * (1 + r) ^ 2 * Kd_real dh (r ^ 2) 1) =
        4 * d * (1 - d) * t0 * (1 - r ^ 2) ^ 2 * Kd_real dh (r ^ 2) 1 := by ring
    linarith [hD_ge_base, hrem, hid]
  · -- Part 2: `lamBRaw / lam ≤ D_twoPt / (4 * t0)`
    rw [le_div_iff₀ (mul_pos (by norm_num) ht0_pos)]
    have hrem2 : w0_hi * d * t0 ^ 3 * (1 - r) ^ 2 * (1 + r) ≤
        w0_hi * dh * t0 ^ 3 * (1 - r) ^ 2 * (1 + r) := by
      have hnn : 0 ≤ w0_hi * t0 ^ 3 * (1 - r) ^ 2 * (1 + r) := by positivity
      calc w0_hi * d * t0 ^ 3 * (1 - r) ^ 2 * (1 + r)
          = d * (w0_hi * t0 ^ 3 * (1 - r) ^ 2 * (1 + r)) := by ring
        _ ≤ dh * (w0_hi * t0 ^ 3 * (1 - r) ^ 2 * (1 + r)) := mul_le_mul_of_nonneg_right hd_dh hnn
        _ = w0_hi * dh * t0 ^ 3 * (1 - r) ^ 2 * (1 + r) := by ring
    linarith [hD_ge_base, hrem2]

/-- Method A lower bound on `Spair_twoPt / (4 t0)` on `0 ≤ r < 1`, `0 < t0 ≤ 1/64`. -/
private theorem reg2_Spair_methodA {al r t0 cg_hi : ℝ}
    (hal0 : 0 < al) (hal1 : al < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0_pos : 0 < t0) (ht0_le : t0 ≤ 1 / 64)
    (hcg_pos : 0 < cg_hi)
    (hcg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), cg_kern t ≤ cg_hi) :
    (al * r + (1 - al)) * (1 - cg_hi * t0) ≤
      Spair_twoPt al (1 - t0 ^ 2) (1 - r ^ 2 * t0 ^ 2) / (4 * t0) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) ht0_pos)]
  unfold Spair_twoPt
  have hrt_nn : 0 ≤ r * t0 := mul_nonneg hr0 ht0_pos.le
  have hrt_le : r * t0 ≤ t0 := by nlinarith
  have hrt2 : r ^ 2 * t0 ^ 2 = (r * t0) ^ 2 := by ring
  rw [hrt2, G_kern_corner_one hrt_nn ((hrt_le.trans ht0_le).trans (by norm_num)),
      G_kern_corner_one ht0_pos.le (ht0_le.trans (by norm_num))]
  have hgt_eq : ∀ t : ℝ, gtilde_kern t = 4 * (1 - t * cg_kern t) := fun t => by
    unfold gtilde_kern cg_kern; ring
  rw [hgt_eq (r * t0), hgt_eq t0]
  have hcg1 : (r * t0) * cg_kern (r * t0) ≤ cg_hi * t0 := by
    calc (r * t0) * cg_kern (r * t0)
        ≤ (r * t0) * cg_hi := mul_le_mul_of_nonneg_left (hcg _ ⟨hrt_nn, hrt_le.trans ht0_le⟩) hrt_nn
      _ ≤ t0 * cg_hi := mul_le_mul_of_nonneg_right hrt_le hcg_pos.le
      _ = cg_hi * t0 := mul_comm _ _
  have hcg2 : t0 * cg_kern t0 ≤ cg_hi * t0 := by
    calc t0 * cg_kern t0 ≤ t0 * cg_hi :=
          mul_le_mul_of_nonneg_left (hcg _ ⟨ht0_pos.le, ht0_le⟩) ht0_pos.le
      _ = cg_hi * t0 := mul_comm _ _
  have hterm1 : al * (r * t0 * (4 * (1 - cg_hi * t0))) ≤
      al * (r * t0 * (4 * (1 - r * t0 * cg_kern (r * t0)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hrt_nn) hal0.le
  have hterm2 : (1 - al) * (t0 * (4 * (1 - cg_hi * t0))) ≤
      (1 - al) * (t0 * (4 * (1 - t0 * cg_kern t0))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) ht0_pos.le) (by linarith)
  linarith

/-- Method A Tag 1 AM-GM lower bound on `4 (1 + r)^2 Kd_real dh (r^2) 1 (al r + 1 - al)` for `0 < r0
≤ r < 1`. -/
private theorem reg2_amgm_bound {al r0 r dh : ℝ}
    (hal0 : 0 < al) (hal1 : al < 1)
    (hr0_pos : 0 < r0) (hr0_r : r0 ≤ r) (hr1 : r < 1)
    (hdh0 : 0 < dh) (hdh2 : dh ≤ 1 / 2) :
    let qHi := dh * (1 - dh) * (1 - r0 ^ 2) ^ 2 / r0 ^ 2
    let sq1q := Real.sqrt (1 + qHi)
    let f1 := (1 + sq1q) / 2
    let f2 := (1 + Real.sqrt (1 + (sq1q - 1) / 2)) / 2
    let prodLo := 1 / (f1 * f2)
    let c11 := 1 + 2 * Real.sqrt (al * (1 - al))
    prodLo * c11 ≤ 4 * (1 + r) ^ 2 * Kd_real dh (r ^ 2) 1 * (al * r + (1 - al)) := by
  intro qHi sq1q f1 f2 prodLo c11
  have hr_pos : 0 < r := lt_of_lt_of_le hr0_pos hr0_r
  have h1mdh_pos : 0 < 1 - dh := by linarith
  set q := dh * (1 - dh) * (1 - r ^ 2) ^ 2 / r ^ 2
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_le : q ≤ qHi := by
    have hfrac : (1 - r ^ 2) / r ≤ (1 - r0 ^ 2) / r0 := by
      have e1 : (1 - r ^ 2) / r = 1 / r - r := by have := hr_pos.ne'; field_simp
      have e2 : (1 - r0 ^ 2) / r0 = 1 / r0 - r0 := by have := hr0_pos.ne'; field_simp
      rw [e1, e2]
      have hinv : 1 / r ≤ 1 / r0 := one_div_le_one_div_of_le hr0_pos hr0_r
      linarith
    have hfrac_nn : 0 ≤ (1 - r ^ 2) / r := div_nonneg (by nlinarith) hr_pos.le
    have hsq_le : (1 - r ^ 2) ^ 2 / r ^ 2 ≤ (1 - r0 ^ 2) ^ 2 / r0 ^ 2 := by
      calc (1 - r ^ 2) ^ 2 / r ^ 2 = ((1 - r ^ 2) / r) ^ 2 := (div_pow _ _ 2).symm
        _ ≤ ((1 - r0 ^ 2) / r0) ^ 2 := pow_le_pow_left₀ hfrac_nn hfrac 2
        _ = (1 - r0 ^ 2) ^ 2 / r0 ^ 2 := div_pow _ _ 2
    change dh * (1 - dh) * (1 - r ^ 2) ^ 2 / r ^ 2 ≤ dh * (1 - dh) * (1 - r0 ^ 2) ^ 2 / r0 ^ 2
    calc dh * (1 - dh) * (1 - r ^ 2) ^ 2 / r ^ 2
        = (dh * (1 - dh)) * ((1 - r ^ 2) ^ 2 / r ^ 2) := by ring
      _ ≤ (dh * (1 - dh)) * ((1 - r0 ^ 2) ^ 2 / r0 ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (mul_pos hdh0 h1mdh_pos).le
      _ = dh * (1 - dh) * (1 - r0 ^ 2) ^ 2 / r0 ^ 2 := by ring
  set s := Real.sqrt (1 + q)
  have hs_ge1 : 1 ≤ s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hs_le : s ≤ sq1q := Real.sqrt_le_sqrt (by linarith)
  have hsq1q_ge1 : 1 ≤ sq1q := hs_ge1.trans hs_le
  have hf1_pos : 0 < f1 := by change 0 < (1 + sq1q) / 2; linarith
  have hf2_pos : 0 < f2 := by
    change 0 < (1 + Real.sqrt (1 + (sq1q - 1) / 2)) / 2
    linarith [Real.sqrt_nonneg (1 + (sq1q - 1) / 2)]
  -- Upper bound on the denominator of `Kd_real dh (r^2) 1`
  have hkd_ge : ((1 + r) / r) * prodLo ≤ 4 * (1 + r) ^ 2 * Kd_real dh (r ^ 2) 1 := by
    unfold Kd_real
    dsimp only
    set m := r ^ 2 * 1 + dh * (1 - dh) * (1 - r ^ 2) ^ 2
    have hm_eq : m = r ^ 2 * (1 + q) := by
      dsimp [m, q]; have hr_ne := hr_pos.ne'; field_simp [hr_ne]
    have hsm : Real.sqrt m = r * s := by
      rw [hm_eq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
    have hsr2 : Real.sqrt (r ^ 2 * 1) = r := by rw [mul_one, Real.sqrt_sq hr_pos.le]
    have hsr : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr_pos.le
    rw [hsm, hsr2, hsr, Real.sqrt_one]
    have hd1_le : r * s + r ≤ 2 * r * f1 := by
      change r * s + r ≤ 2 * r * ((1 + sq1q) / 2)
      have : 2 * r * ((1 + sq1q) / 2) = r * (1 + sq1q) := by ring
      rw [this]; nlinarith
    have hd2_le : Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) + r + 1 ≤ 2 * (1 + r) * f2 := by
      have hin : r ^ 2 + 1 + 2 * (r * s) ≤ (1 + r) ^ 2 * (1 + (sq1q - 1) / 2) := by
        have h4r : 4 * r ≤ (1 + r) ^ 2 := by nlinarith [sq_nonneg (1 - r)]
        have hs1_nn : 0 ≤ s - 1 := by linarith
        calc r ^ 2 + 1 + 2 * (r * s)
            = (1 + r) ^ 2 + (4 * r) * ((s - 1) / 2) := by ring
          _ ≤ (1 + r) ^ 2 + (1 + r) ^ 2 * ((s - 1) / 2) := by
              nlinarith
          _ ≤ (1 + r) ^ 2 + (1 + r) ^ 2 * ((sq1q - 1) / 2) := by
              nlinarith
          _ = (1 + r) ^ 2 * (1 + (sq1q - 1) / 2) := by ring
      have hsq_in : Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) ≤
          (1 + r) * Real.sqrt (1 + (sq1q - 1) / 2) := by
        calc Real.sqrt (r ^ 2 + 1 + 2 * (r * s))
            ≤ Real.sqrt ((1 + r) ^ 2 * (1 + (sq1q - 1) / 2)) := Real.sqrt_le_sqrt hin
          _ = (1 + r) * Real.sqrt (1 + (sq1q - 1) / 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      change Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) + r + 1 ≤
        2 * (1 + r) * ((1 + Real.sqrt (1 + (sq1q - 1) / 2)) / 2)
      linarith
    have hd1_pos : 0 < r * s + r := by positivity
    have hd2_pos : 0 < Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) + r + 1 := by positivity
    have hden_le : (r * s + r) * (Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) + r + 1) ≤
        4 * r * (1 + r) * (f1 * f2) := by
      calc (r * s + r) * (Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) + r + 1)
          ≤ (2 * r * f1) * (2 * (1 + r) * f2) :=
            mul_le_mul hd1_le hd2_le hd2_pos.le (by positivity)
        _ = 4 * r * (1 + r) * (f1 * f2) := by ring
    have hinv_ge : 1 / (4 * r * (1 + r) * (f1 * f2)) ≤
        1 / ((r * s + r) * (Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) + r + 1)) :=
      one_div_le_one_div_of_le (mul_pos hd1_pos hd2_pos) hden_le
    calc ((1 + r) / r) * prodLo
        = 4 * (1 + r) ^ 2 * (1 / (4 * r * (1 + r) * (f1 * f2))) := by
          change ((1 + r) / r) * (1 / (f1 * f2)) = _
          have hr_ne := hr_pos.ne'
          have h1pr_ne : 1 + r ≠ 0 := by linarith
          have hf_ne : f1 * f2 ≠ 0 := (mul_pos hf1_pos hf2_pos).ne'
          field_simp [hr_ne, h1pr_ne, hf_ne]
      _ ≤ 4 * (1 + r) ^ 2 *
          (1 / ((r * s + r) * (Real.sqrt (r ^ 2 + 1 + 2 * (r * s)) + r + 1))) :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
  -- AM-GM on `((1 + r) / r) * (al * r + (1 - al))`
  have hamgm : c11 ≤ ((1 + r) / r) * (al * r + (1 - al)) := by
    change 1 + 2 * Real.sqrt (al * (1 - al)) ≤ ((1 + r) / r) * (al * r + (1 - al))
    have h1mal : 0 < 1 - al := by linarith
    have hexp : ((1 + r) / r) * (al * r + (1 - al)) = 1 + al * r + (1 - al) / r := by
      have hr_ne := hr_pos.ne'; field_simp [hr_ne]; ring
    rw [hexp]
    have hsq_prod : Real.sqrt (al * (1 - al)) = Real.sqrt (al * r) * Real.sqrt ((1 - al) / r) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; have hr_ne := hr_pos.ne'; field_simp [hr_ne]
    rw [hsq_prod]
    have h1 := Real.sq_sqrt (mul_pos hal0 hr_pos).le
    have h2 := Real.sq_sqrt (div_pos h1mal hr_pos).le
    nlinarith [sq_nonneg (Real.sqrt (al * r) - Real.sqrt ((1 - al) / r))]
  have hprod_pos : 0 < prodLo := one_div_pos.mpr (mul_pos hf1_pos hf2_pos)
  have halLin_pos : 0 < al * r + (1 - al) := by nlinarith
  calc prodLo * c11
      ≤ prodLo * (((1 + r) / r) * (al * r + (1 - al))) :=
        mul_le_mul_of_nonneg_left hamgm hprod_pos.le
    _ = (((1 + r) / r) * prodLo) * (al * r + (1 - al)) := by ring
    _ ≤ (4 * (1 + r) ^ 2 * Kd_real dh (r ^ 2) 1) * (al * r + (1 - al)) :=
        mul_le_mul_of_nonneg_right hkd_ge halLin_pos.le

/-- Method B lower bound on `D_twoPt` using local `w0_hi` and `rem1` (plus `rem2` when `r0 > 0`). -/
private theorem reg2_D_methodB {r0 r t0a t0 t0b d dh w0_hi kd_lb kdPq_lb rem_val : ℝ}
    (hr0_nn : 0 ≤ r0) (hr0_r : r0 ≤ r) (hr1 : r < 1)
    (ht0a_pos : 0 < t0a) (ht0a_t0 : t0a ≤ t0) (ht0_t0b : t0 ≤ t0b) (ht0b_le : t0b ≤ 1 / 8)
    (hd0 : 0 < d) (hd_dh : d ≤ dh) (hdh : dh < 1 / 16)
    (hw0_nn : 0 ≤ w0_hi)
    (hw0 : ∀ t ∈ Set.Ioo (r * t0) t0, w0_kern t ≤ w0_hi)
    (hkd : kd_lb ≤ Kd_real dh (r ^ 2) 1)
    (hkdPq : kdPq_lb ≤ Kd_real dh (1 - t0 ^ 2) (1 - r ^ 2 * t0 ^ 2))
    (hrem : rem_val = w0_hi * t0b ^ 2 / ((1 - dh) * (1 + r0)) ∨
            (0 < r0 ∧ rem_val = t0b ^ 3 * w0_hi / (2 * r0 * t0a))) :
    let p0 := 1 - t0 ^ 2
    let p1 := 1 - r ^ 2 * t0 ^ 2
    let z := p1 - p0
    d * (1 - d) * (z ^ 2 / t0 ^ 3) * (4 * kd_lb + 4 * t0a ^ 3 * kdPq_lb - rem_val) ≤
      D_twoPt p0 p1 d := by
  intro p0 p1 z
  have hr_nn : 0 ≤ r := hr0_nn.trans hr0_r
  have ht0_pos : 0 < t0 := lt_of_lt_of_le ht0a_pos ht0a_t0
  have hdh2 : dh ≤ 1 / 2 := by linarith only [hdh]
  have hd2 : d ≤ 1 / 2 := hd_dh.trans hdh2
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith only [hr_nn, hr1]
  have ht02_pos : 0 < t0 ^ 2 := sq_pos_of_pos ht0_pos
  have hp0_pos : 0 < p0 := by change 0 < 1 - t0 ^ 2; nlinarith only [ht0_pos, ht0_t0b, ht0b_le]
  have hp01 : p0 < p1 := by change 1 - t0 ^ 2 < 1 - r ^ 2 * t0 ^ 2; nlinarith only [hr2_lt1,
    ht02_pos]
  have hp1_le1 : p1 ≤ 1 := by
    change 1 - r ^ 2 * t0 ^ 2 ≤ 1
    linarith [sq_nonneg (r * t0), show r ^ 2 * t0 ^ 2 = (r * t0) ^ 2 by ring]
  have hz_pos : 0 < z := sub_pos.mpr hp01
  have hz_eq : z = t0 ^ 2 * (1 - r ^ 2) := by change (1 - r ^ 2 * t0 ^ 2) - (1 - t0 ^ 2) = _; ring
  have hsym := D_twoPt_symm_kd_eq hp0_pos.le hp01 hp1_le1 hd0 hd2
  have e1 : 1 - p1 = r ^ 2 * t0 ^ 2 := by change 1 - (1 - r ^ 2 * t0 ^ 2) = _; ring
  have e0 : 1 - p0 = t0 ^ 2 := by change 1 - (1 - t0 ^ 2) = _; ring
  change D_twoPt p0 p1 d =
    4 * d * (1 - d) * z ^ 2 * (Kd_real d (1 - p1) (1 - p0) + Kd_real d p0 p1) -
    D_twoPt (1 - p1) (1 - p0) d at hsym
  rw [e1, e0, Kd_real_homog hd0.le hd2 hr_nn ht0_pos] at hsym
  -- `Kd_real` lower bounds
  have hkd_le : kd_lb ≤ Kd_real d (r ^ 2) 1 :=
    hkd.trans (Kd_real_anti_d hd0 hd_dh hdh2 (sq_nonneg r) hr2_lt1.le one_pos)
  have hkdPq_le : kdPq_lb ≤ Kd_real d p0 p1 :=
    hkdPq.trans (Kd_real_anti_d hd0 hd_dh hdh2 hp0_pos.le hp01.le (hp0_pos.trans hp01))
  have hkdPq_pos : 0 < Kd_real d p0 p1 :=
    Kd_real_pos hd0 hd2 hp0_pos.le hp01.le (hp0_pos.trans hp01)
  have ht0a3_le : 4 * t0a ^ 3 ≤ 4 * t0 ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0a_pos.le ht0a_t0 3) (by norm_num)
  have hterm_pq : (4 * t0a ^ 3) * kdPq_lb ≤ (4 * t0 ^ 3) * Kd_real d p0 p1 :=
    mul_le_mul_of_nonneg_right_val (by positivity) ht0a3_le hkdPq_le hkdPq_pos.le
  -- Upper bound on `D_mir := D_twoPt (r^2 t0^2) (t0^2) d`
  have hd2_mir : ∀ w ∈ Set.Ioo (r ^ 2 * t0 ^ 2) (t0 ^ 2),
      -deriv (deriv G_kern) w ≤ w0_hi / Real.sqrt w := by
    intro w hw
    have hw_pos : 0 < w := lt_of_le_of_lt (by positivity) hw.1
    set tw := Real.sqrt w
    have htw_pos : 0 < tw := Real.sqrt_pos.mpr hw_pos
    have htw_sq : tw ^ 2 = w := Real.sq_sqrt hw_pos.le
    have htw_gt : r * t0 < tw := by
      have hrt2 : (r * t0) ^ 2 = r ^ 2 * t0 ^ 2 := by ring
      have : Real.sqrt ((r * t0) ^ 2) < Real.sqrt w :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [hrt2, hw.1])
      rwa [Real.sqrt_sq (mul_nonneg hr_nn ht0_pos.le)] at this
    have htw_lt : tw < t0 := by
      have : Real.sqrt w < Real.sqrt (t0 ^ 2) := Real.sqrt_lt_sqrt hw_pos.le hw.2
      rwa [Real.sqrt_sq ht0_pos.le] at this
    have hd2_eq := (G_deriv_corner_zero htw_pos ((htw_lt.le.trans (ht0_t0b.trans ht0b_le)).trans
      (by norm_num))).2.1
    rw [htw_sq] at hd2_eq; rw [hd2_eq]
    exact div_le_div_of_nonneg_right (hw0 tw ⟨htw_gt, htw_lt⟩) htw_pos.le
  have h1md_pos : 0 < 1 - d := by linarith only [hd2]
  have hmir_le : D_twoPt (r ^ 2 * t0 ^ 2) (t0 ^ 2) d ≤ d * (1 - d) * (z ^ 2 / t0 ^ 3) * rem_val :=
    by
    rcases hrem with rfl | ⟨hr0_pos, rfl⟩
    · -- `rem1`: `w0_hi * t0b^2 / ((1 - dh) * (1 + r0))`
      have hm1 := D_twoPt_le_of_neg_d2_le_div_sqrt (a := r ^ 2 * t0 ^ 2) (b := t0 ^ 2)
        (by positivity) (by nlinarith only [hr2_lt1, ht02_pos])
        (by nlinarith only [ht0_pos, ht0_t0b, ht0b_le]) hd0.le hd2 hw0_nn hd2_mir
      have hsq1 : Real.sqrt (t0 ^ 2) = t0 := Real.sqrt_sq ht0_pos.le
      have hsq2 : Real.sqrt (r ^ 2 * t0 ^ 2) = r * t0 := by
        have : r ^ 2 * t0 ^ 2 = (r * t0) ^ 2 := by ring
        rw [this, Real.sqrt_sq (mul_nonneg hr_nn ht0_pos.le)]
      have hdiff : t0 ^ 2 - r ^ 2 * t0 ^ 2 = z := by rw [hz_eq]; ring
      rw [hsq1, hsq2, hdiff] at hm1
      have h1mdh_pos : 0 < 1 - dh := by linarith only [hdh]
      have h1pr0_pos : 0 < 1 + r0 := by linarith only [hr0_nn]
      have h1pr_pos : 0 < 1 + r := by linarith only [hr_nn]
      have hnum : w0_hi * t0 ^ 2 ≤ w0_hi * t0b ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0_pos.le ht0_t0b 2) hw0_nn
      have hden : (1 - dh) * (1 + r0) ≤ (1 - d) * (1 + r) :=
        mul_le_mul (by linarith only [hd_dh]) (by linarith only [hr0_r]) h1pr0_pos.le h1md_pos.le
      have hfrac : w0_hi * t0 ^ 2 / ((1 - d) * (1 + r)) ≤
          w0_hi * t0b ^ 2 / ((1 - dh) * (1 + r0)) := by
        rw [div_le_div_iff₀ (mul_pos h1md_pos h1pr_pos) (mul_pos h1mdh_pos h1pr0_pos)]
        exact mul_le_mul hnum hden (mul_pos h1mdh_pos h1pr0_pos).le (by positivity)
      calc D_twoPt (r ^ 2 * t0 ^ 2) (t0 ^ 2) d
          ≤ w0_hi * d * z ^ 2 / (t0 + r * t0) := hm1
        _ = d * (1 - d) * (z ^ 2 / t0 ^ 3) * (w0_hi * t0 ^ 2 / ((1 - d) * (1 + r))) := by
            have ht_ne := ht0_pos.ne'
            have hd_ne := h1md_pos.ne'
            have hr_ne : 1 + r ≠ 0 := h1pr_pos.ne'
            have hr_sum : t0 + r * t0 = t0 * (1 + r) := by ring
            rw [hr_sum]; field_simp [ht_ne, hd_ne, hr_ne]
        _ ≤ d * (1 - d) * (z ^ 2 / t0 ^ 3) * (w0_hi * t0b ^ 2 / ((1 - dh) * (1 + r0))) :=
            mul_le_mul_of_nonneg_left hfrac
              (mul_nonneg (mul_nonneg hd0.le h1md_pos.le) (div_nonneg (sq_nonneg _) (by
                positivity)))
    · -- `rem2`: `t0b^3 * w0_hi / (2 * r0 * t0a)` when `r0 > 0`
      have hr_pos : 0 < r := lt_of_lt_of_le hr0_pos hr0_r
      have hm2 := D_twoPt_le_of_neg_d2_le (a := r ^ 2 * t0 ^ 2) (b := t0 ^ 2) (C := w0_hi / (r *
        t0))
        (by positivity) (by nlinarith only [hr2_lt1, ht02_pos])
        (by nlinarith only [ht0_pos, ht0_t0b, ht0b_le]) hd0.le (by linarith only [hd2]) (fun w hw
          => by
          have hrt2 : (r * t0) ^ 2 = r ^ 2 * t0 ^ 2 := by ring
          have htw_gt : r * t0 < Real.sqrt w := by
            have : Real.sqrt ((r * t0) ^ 2) < Real.sqrt w :=
              Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [hrt2, hw.1])
            rwa [Real.sqrt_sq (mul_nonneg hr_nn ht0_pos.le)] at this
          exact (hd2_mir w hw).trans
            (div_le_div_of_nonneg_left hw0_nn (mul_pos hr_pos ht0_pos) htw_gt.le))
      have hdiff : t0 ^ 2 - r ^ 2 * t0 ^ 2 = z := by rw [hz_eq]; ring
      rw [hdiff] at hm2
      have ht03_le : t0 ^ 2 * t0a ≤ t0b ^ 3 := by
        have ht2 : t0 ^ 2 ≤ t0b ^ 2 := pow_le_pow_left₀ ht0_pos.le ht0_t0b 2
        have hta : t0a ≤ t0b := ht0a_t0.trans ht0_t0b
        calc t0 ^ 2 * t0a ≤ t0b ^ 2 * t0b := mul_le_mul ht2 hta ht0a_pos.le (sq_nonneg _)
          _ = t0b ^ 3 := by ring
      have hfrac : w0_hi * t0 ^ 2 / (2 * r) ≤ t0b ^ 3 * w0_hi / (2 * r0 * t0a) := by
        rw [div_le_div_iff₀ (mul_pos two_pos hr_pos) (mul_pos (mul_pos two_pos hr0_pos) ht0a_pos)]
        have h2rw : 2 * r0 * w0_hi ≤ 2 * r * w0_hi :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr0_r two_pos.le) hw0_nn
        calc w0_hi * t0 ^ 2 * (2 * r0 * t0a)
            = (2 * r0 * w0_hi) * (t0 ^ 2 * t0a) := by ring
          _ ≤ (2 * r * w0_hi) * t0b ^ 3 :=
              mul_le_mul h2rw ht03_le (by positivity) (by positivity)
          _ = t0b ^ 3 * w0_hi * (2 * r) := by ring
      calc D_twoPt (r ^ 2 * t0 ^ 2) (t0 ^ 2) d
          ≤ (1 / 2) * d * (1 - d) * z ^ 2 * (w0_hi / (r * t0)) := hm2
        _ = d * (1 - d) * (z ^ 2 / t0 ^ 3) * (w0_hi * t0 ^ 2 / (2 * r)) := by
            have ht_ne := ht0_pos.ne'; have hr_ne := hr_pos.ne'
            field_simp [ht_ne, hr_ne]
        _ ≤ d * (1 - d) * (z ^ 2 / t0 ^ 3) * (t0b ^ 3 * w0_hi / (2 * r0 * t0a)) :=
            mul_le_mul_of_nonneg_left hfrac
              (mul_nonneg (mul_nonneg hd0.le h1md_pos.le) (div_nonneg (sq_nonneg _) (by
                positivity)))
  have hfac_nn : 0 ≤ d * (1 - d) * (z ^ 2 / t0 ^ 3) :=
    mul_nonneg (mul_nonneg hd0.le h1md_pos.le) (div_nonneg (sq_nonneg _) (by positivity))
  have hmain : d * (1 - d) * (z ^ 2 / t0 ^ 3) * (4 * kd_lb + 4 * t0a ^ 3 * kdPq_lb) ≤
      4 * d * (1 - d) * z ^ 2 * (Kd_real d (r ^ 2) 1 / t0 ^ 3 + Kd_real d p0 p1) := by
    have hsum : 4 * kd_lb + 4 * t0a ^ 3 * kdPq_lb ≤
        4 * Kd_real d (r ^ 2) 1 + 4 * t0 ^ 3 * Kd_real d p0 p1 := by linarith only [hkd_le,
          hterm_pq]
    calc d * (1 - d) * (z ^ 2 / t0 ^ 3) * (4 * kd_lb + 4 * t0a ^ 3 * kdPq_lb)
        ≤ d * (1 - d) * (z ^ 2 / t0 ^ 3) * (4 * Kd_real d (r ^ 2) 1 + 4 * t0 ^ 3 * Kd_real d p0 p1)
          :=
          mul_le_mul_of_nonneg_left hsum hfac_nn
      _ = 4 * d * (1 - d) * z ^ 2 * (Kd_real d (r ^ 2) 1 / t0 ^ 3 + Kd_real d p0 p1) := by
          have ht_ne := ht0_pos.ne'; field_simp [ht_ne]
  linarith only [hsym, hmain, hmir_le]

/-- Method B shift upper bound `sh / (z / t0) ≤ shPolHi`. -/
private theorem reg2_sh_methodB {r0 r t0a t0 t0b gp_lb : ℝ}
    (hr0_nn : 0 ≤ r0) (hr0_r : r0 ≤ r) (hr1 : r < 1)
    (ht0a_pos : 0 < t0a) (ht0a_t0 : t0a ≤ t0) (ht0_t0b : t0 ≤ t0b) (ht0b_le : t0b ≤ 1 / 8)
    (hgp : gp_lb ≤ G_deriv1 (t0b ^ 2)) :
    let p0 := 1 - t0 ^ 2
    let p1 := 1 - r ^ 2 * t0 ^ 2
    let z := p1 - p0
    sh_twoPt p0 p1 / (z / t0) ≤
      (1 / (cL_real * (1 + r0)) -
       t0a / (cL_real * (Real.sqrt (1 - t0a ^ 2) + Real.sqrt (1 - (r0 * t0a) ^ 2)))) +
      t0b * (1 - gp_lb / (4 * cL_real)) := by
  intro p0 p1 z
  have hr_nn : 0 ≤ r := hr0_nn.trans hr0_r
  have ht0_pos : 0 < t0 := lt_of_lt_of_le ht0a_pos ht0a_t0
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have ht02_pos : 0 < t0 ^ 2 := sq_pos_of_pos ht0_pos
  have hp0_pos : 0 < p0 := by change 0 < 1 - t0 ^ 2; nlinarith [ht0_t0b, ht0b_le]
  have hp01 : p0 < p1 := by change 1 - t0 ^ 2 < 1 - r ^ 2 * t0 ^ 2; nlinarith
  have hp1_le1 : p1 ≤ 1 := by change 1 - r ^ 2 * t0 ^ 2 ≤ 1; nlinarith [sq_nonneg (r * t0)]
  obtain ⟨ξ, hξ, hsh_id⟩ := sh_div_z_upper hp0_pos hp01 hp1_le1
  have e0 : 1 - p0 = t0 ^ 2 := by change 1 - (1 - t0 ^ 2) = _; ring
  have e1 : 1 - p1 = (r * t0) ^ 2 := by change 1 - (1 - r ^ 2 * t0 ^ 2) = _; ring
  have hz_ne : z ≠ 0 := (sub_pos.mpr hp01).ne'
  have ht_ne : t0 ≠ 0 := ht0_pos.ne'
  have hdiv_eq : sh_twoPt p0 p1 / (z / t0) = t0 * (sh_twoPt p0 p1 / z) := by field_simp [hz_ne,
    ht_ne]
  rw [hdiv_eq, hsh_id, e0, e1, Real.sqrt_sq ht0_pos.le, Real.sqrt_sq (mul_nonneg hr_nn ht0_pos.le)]
  -- Term 1: `t0 / (cL * (t0 + r * t0)) = 1 / (cL * (1 + r)) ≤ 1 / (cL * (1 + r0))`
  have ht1 : t0 * (1 / (cL_real * (t0 + r * t0))) ≤ 1 / (cL_real * (1 + r0)) := by
    have heq : t0 * (1 / (cL_real * (t0 + r * t0))) = 1 / (cL_real * (1 + r)) := by
      have ht_ne := ht0_pos.ne'
      have hcL_ne := cL_real_pos.ne'
      have h1pr_ne : 1 + r ≠ 0 := by linarith
      have hr_sum : t0 + r * t0 = t0 * (1 + r) := by ring
      rw [hr_sum]; field_simp [ht_ne, hcL_ne, h1pr_ne]
    rw [heq]
    exact one_div_le_one_div_of_le (mul_pos cL_real_pos (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) cL_real_pos.le)
  -- Term 2 (subtracted): monotone in `(r, t0)`
  have hden_pq_pos : 0 < Real.sqrt p0 + Real.sqrt p1 :=
    add_pos (Real.sqrt_pos.mpr hp0_pos) (Real.sqrt_pos.mpr (hp0_pos.trans hp01))
  have hden_lo_ge : Real.sqrt p0 + Real.sqrt p1 ≤
      Real.sqrt (1 - t0a ^ 2) + Real.sqrt (1 - (r0 * t0a) ^ 2) := by
    have hs1 : t0a ^ 2 ≤ t0 ^ 2 := pow_le_pow_left₀ ht0a_pos.le ht0a_t0 2
    have hs2 : (r0 * t0a) ^ 2 ≤ (r * t0) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr0_nn ht0a_pos.le)
        (mul_le_mul hr0_r ht0a_t0 ht0a_pos.le hr_nn) 2
    exact add_le_add
      (Real.sqrt_le_sqrt (by change 1 - t0 ^ 2 ≤ _; linarith))
      (Real.sqrt_le_sqrt (by change 1 - r ^ 2 * t0 ^ 2 ≤ _; linarith))
  have hden_lo_pos : 0 < Real.sqrt (1 - t0a ^ 2) + Real.sqrt (1 - (r0 * t0a) ^ 2) :=
    lt_of_lt_of_le hden_pq_pos hden_lo_ge
  have ht2 : t0a / (cL_real * (Real.sqrt (1 - t0a ^ 2) + Real.sqrt (1 - (r0 * t0a) ^ 2))) ≤
      t0 * (1 / (cL_real * (Real.sqrt p0 + Real.sqrt p1))) := by
    rw [mul_one_div, div_le_div_iff₀ (mul_pos cL_real_pos hden_lo_pos) (mul_pos cL_real_pos
      hden_pq_pos)]
    exact mul_le_mul ht0a_t0 (mul_le_mul_of_nonneg_left hden_lo_ge cL_real_pos.le)
      (mul_pos cL_real_pos hden_pq_pos).le ht0_pos.le
  -- Term 3: `t0 * (1 - G_deriv1 ξ / (4 L)) ≤ t0b * (1 - gp_lb / (4 L))`
  have hξ0 : 0 ≤ ξ := by rw [e1] at hξ; exact (sq_nonneg _).trans hξ.1.le
  have hξ_t0b : ξ ≤ t0b ^ 2 := by
    rw [e0] at hξ; exact hξ.2.le.trans (pow_le_pow_left₀ ht0_pos.le ht0_t0b 2)
  have ht0b2_lt1 : t0b ^ 2 < 1 := by nlinarith
  have hgp_le : gp_lb ≤ G_deriv1 ξ :=
    hgp.trans (G_deriv1_strictAntiOn.antitoneOn
      ⟨hξ0, lt_of_le_of_lt hξ_t0b ht0b2_lt1⟩ ⟨sq_nonneg _, ht0b2_lt1⟩ hξ_t0b)
  have hd_le_4L : G_deriv1 ξ ≤ 4 * cL_real :=
    G_deriv1_le_fourL hξ0 (lt_of_le_of_lt hξ_t0b ht0b2_lt1)
  have hfac_nn : 0 ≤ 1 - G_deriv1 ξ / (4 * cL_real) := by
    rw [sub_nonneg, div_le_one four_cL_real_pos]; exact hd_le_4L
  have hfac_le : 1 - G_deriv1 ξ / (4 * cL_real) ≤ 1 - gp_lb / (4 * cL_real) := by
    linarith [div_le_div_of_nonneg_right hgp_le four_cL_real_pos.le]
  have ht3 : t0 * (1 - G_deriv1 ξ / (4 * cL_real)) ≤ t0b * (1 - gp_lb / (4 * cL_real)) :=
    mul_le_mul ht0_t0b hfac_le hfac_nn (ht0_pos.le.trans ht0_t0b)
  linarith

/-! ## Main Region 2 Soundness Theorem -/

private theorem firstMethodLambdaEnclosure (b : BandSpec) (r0 r1 t0a t0b dlS dhS : B)
    (qr qt0 qd : ℝ) (hqt0_pos : 0 < qt0) (hqd0 : 0 < qd) (hdl_qd : dlS.mid ≤ qd)
    (hdh_pos : 0 < dhS.mid) (hqd2 : qd ≤ 1 / 2) (hdh2 : dhS.mid ≤ 1 / 2) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    ∀ (_hqr2_lt1 : qr ^ 2 < 1),
    ∀ (_hD_nn : 0 ≤ D_twoPt qp0 qp1 qd),
    ∀ (_hlam_pos : 0 < b.lamR),
    ∀ (_hmem_dl : Bmem dlS dlS.mid),
    ∀ (_hmem_dh : Bmem dhS dhS.mid),
    ∀ (_hmem_rIv : Bmem (r0.hull r1) qr),
    ∀ (_hmem_t0Iv : Bmem (t0a.hull t0b) qt0),
    ∀ (w0s_ub : ℝ),
    ∀ (_hmem_w0s : Bmem fastCT0Small.w0Hi w0s_ub),
    ∀ (_hmem_kd : Bmem (KdRArb (r0.hull r1) dhS) (Kd_real dhS.mid (qr ^ 2) 1)),
    ∀ (_hD_A2 : qd * (1 - qd) * (1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
        w0s_ub * dhS.mid * qt0 ^ 2 * (1 + qr) * (1 - qr) ^ 2 / 4 ≤
      D_twoPt (1 - qt0 ^ 2) (1 - qr ^ 2 * qt0 ^ 2) qd / (4 * qt0)),
    ∀ (lamBRaw : B),
    ∀ (_hlamBRaw_eq : (if dlS.exactEq B.zero = true then B.zero
      else
        (((b.lam.toB.mul dlS).mul (B.one.sub dlS)).mul
              ((B.one.sub (r0.hull r1).sq).sq.mul
                (KdRArb (r0.hull r1) dhS))).sub
          ((((b.lam.toB.mul fastCT0Small.w0Hi).mul
                    (dhS.mul (t0a.hull t0b).sq)).mul
                ((B.one.add (r0.hull r1)).mul
                  (B.one.sub (r0.hull r1)).sq)).div
            B.four)) =
      lamBRaw),
    ∀ (lamB : B),
    ∀ (_hlamB_eq : (if lamBRaw.nonneg = true then lamBRaw else B.zero) = lamB),
    ∃ lamB_val,
      Bmem lamB lamB_val ∧
        0 ≤ lamB_val ∧ lamB_val ≤ b.lamR * D_twoPt qp0 qp1 qd / (4 * qt0) := by
  intro qp0 qp1 hqr2_lt1 hD_nn hlam_pos hmem_dl hmem_dh hmem_rIv hmem_t0Iv w0s_ub hmem_w0s hmem_kd
    hD_A2 lamBRaw hlamBRaw_eq lamB hlamB_eq
  rw [← hlamB_eq]
  have hzero_le : 0 ≤ b.lamR * D_twoPt qp0 qp1 qd / (4 * qt0) :=
    div_nonneg (mul_nonneg hlam_pos.le hD_nn) (mul_pos (by norm_num) hqt0_pos).le
  by_cases hnnB : B.nonneg lamBRaw = true
  · rw [ite_eq_left hnnB]
    rw [← hlamBRaw_eq] at hnnB ⊢
    by_cases hdz : B.exactEq dlS B.zero = true
    · rw [ite_eq_left hdz]; exact ⟨0, Bmem_zero, le_rfl, hzero_le⟩
    · rw [ite_eq_right hdz] at hnnB ⊢
      set raw_val :=
        ((b.lamR * dlS.mid) * (1 - dlS.mid)) * ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2)
          1) -
        (((b.lamR * w0s_ub) * (dhS.mid * qt0 ^ 2)) * ((1 + qr) * (1 - qr) ^ 2)) / 4
      have hmem_raw : Bmem _ raw_val :=
        Bmem_sub
          (Bmem_mul (Bmem_mul (Bmem_mul (Bmem_RatPair_toB b.lam) hmem_dl) (Bmem_sub
            Bmem_one hmem_dl))
            (Bmem_mul (Bmem_sq (Bmem_sub Bmem_one (Bmem_sq hmem_rIv))) hmem_kd))
          (Bmem_div
            (Bmem_mul (Bmem_mul (Bmem_mul (Bmem_RatPair_toB b.lam) hmem_w0s)
              (Bmem_mul hmem_dh (Bmem_sq hmem_t0Iv)))
              (Bmem_mul (Bmem_add Bmem_one hmem_rIv) (Bmem_sq (Bmem_sub Bmem_one
                hmem_rIv))))
            Bmem_four)
      refine ⟨raw_val, hmem_raw, B.nonneg_sound hnnB hmem_raw, ?_⟩
      have hdl_le : b.lamR * (dlS.mid * (1 - dlS.mid)) ≤ b.lamR * (qd * (1 - qd)) :=
        mul_le_mul_of_nonneg_left (dl_one_sub_dl_le_d_one_sub_d hdl_qd hqd0.le hqd2)
          hlam_pos.le
      have hkd_pos := Kd_real_pos hdh_pos hdh2 (sq_nonneg qr) hqr2_lt1.le one_pos
      have ht1 : ((b.lamR * dlS.mid) * (1 - dlS.mid)) * ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid
        (qr ^ 2) 1) ≤
          (b.lamR * (qd * (1 - qd))) * ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1) := by
        calc ((b.lamR * dlS.mid) * (1 - dlS.mid)) * ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr
          ^ 2) 1)
            = ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1) * (b.lamR * (dlS.mid * (1 -
              dlS.mid))) := by ring
          _ ≤ ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1) * (b.lamR * (qd * (1 - qd)))
            :=
              mul_le_mul_of_nonneg_right_val
                (mul_nonneg (sq_nonneg _) hkd_pos.le) le_rfl hdl_le
                (mul_nonneg hlam_pos.le (mul_nonneg hqd0.le (by linarith only [hqd2])))
          _ = (b.lamR * (qd * (1 - qd))) * ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1)
            := by ring
      have hmul_A2 := mul_le_mul_of_nonneg_left hD_A2 hlam_pos.le
      have hrw : b.lamR * (D_twoPt qp0 qp1 qd / (4 * qt0)) =
          b.lamR * D_twoPt qp0 qp1 qd / (4 * qt0) := (mul_div_assoc _ _ _).symm
      have hexp : b.lamR * (qd * (1 - qd) * (1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
          w0s_ub * dhS.mid * qt0 ^ 2 * (1 + qr) * (1 - qr) ^ 2 / 4) =
          (b.lamR * (qd * (1 - qd))) * ((1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1) -
          (((b.lamR * w0s_ub) * (dhS.mid * qt0 ^ 2)) * ((1 + qr) * (1 - qr) ^ 2)) / 4 := by
            ring
      dsimp only [raw_val, qp0, qp1] at hmul_A2 ⊢
      linarith only [ht1, hmul_A2, hrw, hexp]
  · rw [ite_eq_right hnnB]; exact ⟨0, Bmem_zero, le_rfl, hzero_le⟩

private theorem firstMethodConclude
    (b : BandSpec)
    (hb : b.Valid)
    (dhS : B)
    (qr : ℝ)
    (qt0 : ℝ)
    (qd : ℝ)
    (hqr0 : 0 ≤ qr)
    (hqr1 : qr < 1)
    (hqt0_pos : 0 < qt0)
    (hqd0 : 0 < qd)
    (hqd2 : qd ≤ 1 / 2)
    (hD_nn :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      0 ≤ D_twoPt qp0 qp1 qd)
    (hsh_nn :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      0 ≤ sh_twoPt qp0 qp1)
    (klo_val : ℝ)
    (hklo_pos : 0 < klo_val)
    (hs2_le : s_real qd ^ 2 ≤ 4 * qd * (1 - qd) / klo_val)
    (hqt0_64 : qt0 ≤ 1 / 64)
    (w0s_ub : ℝ)
    (cgs_ub : ℝ)
    (cqs_lb : ℝ)
    (hcqs_bd : ∀ t ∈ Set.Icc 0 (1 / 64), cqs_lb ≤ cq_kern t)
    (lamB_val : ℝ)
    (hD_A1 :
      let dFac1_val : ℝ := 4 * (1 + qr) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
        w0s_ub * qt0 ^ 2 * (1 + qr) / (1 - dhS.mid);
      qd * (1 - qd) * qt0 * (1 - qr) ^ 2 * dFac1_val ≤
        D_twoPt (1 - qt0 ^ 2) (1 - qr ^ 2 * qt0 ^ 2) qd)
    (shFac : B)
    (dFac1 : B)
    (hmem_shFac :
      let shFac_val : ℝ := 1 - cqs_lb / 2 * qt0 * (1 + qr);
      Bmem shFac shFac_val)
    (hmem_dFac1 :
      let dFac1_val : ℝ := 4 * (1 + qr) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
        w0s_ub * qt0 ^ 2 * (1 + qr) / (1 - dhS.mid);
      Bmem dFac1 dFac1_val)
    (hsFac1_pos :
      let alLin_val : ℝ := b.alR * qr + (1 - b.alR);
      let cgFac_val : ℝ := 1 - cgs_ub * qt0;
      let sFac1_val : ℝ := alLin_val * cgFac_val + lamB_val;
      0 < sFac1_val)
    (hSp_A :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      let alLin_val : ℝ := b.alR * qr + (1 - b.alR);
      let cgFac_val : ℝ := 1 - cgs_ub * qt0;
      let sFac1_val : ℝ := alLin_val * cgFac_val + lamB_val;
      4 * qt0 * sFac1_val ≤
        Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    let shFac_val : ℝ := 1 - cqs_lb / 2 * qt0 * (1 + qr);
    let dFac1_val : ℝ := 4 * (1 + qr) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
      w0s_ub * qt0 ^ 2 * (1 + qr) / (1 - dhS.mid);
    let alLin_val : ℝ := b.alR * qr + (1 - b.alR);
    let cgFac_val : ℝ := 1 - cgs_ub * qt0;
    let sFac1_val : ℝ := alLin_val * cgFac_val + lamB_val;
    ∀ (num_val : ℝ),
      shFac.pos = true →
        dFac1.nonneg = true →
          num_val ≤ dFac1_val * sFac1_val →
            b.muR < klo_val * cL_real ^ 2 * num_val / shFac_val ^ 2 →
              b.muR * s_real qd ^ 2 * sh_twoPt qp0 qp1 ^ 2 ≤
                D_twoPt qp0 qp1 qd *
                  (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) := by
  let qp0 : ℝ := 1 - qt0 ^ 2
  let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2
  let shFac_val : ℝ := 1 - cqs_lb / 2 * qt0 * (1 + qr)
  let dFac1_val : ℝ := 4 * (1 + qr) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
    w0s_ub * qt0 ^ 2 * (1 + qr) / (1 - dhS.mid)
  let alLin_val : ℝ := b.alR * qr + (1 - b.alR)
  let cgFac_val : ℝ := 1 - cgs_ub * qt0
  let sFac1_val : ℝ := alLin_val * cgFac_val + lamB_val
  change 0 ≤ D_twoPt qp0 qp1 qd at hD_nn
  change 0 ≤ sh_twoPt qp0 qp1 at hsh_nn
  change qd * (1 - qd) * qt0 * (1 - qr) ^ 2 * dFac1_val ≤
    D_twoPt (1 - qt0 ^ 2) (1 - qr ^ 2 * qt0 ^ 2) qd at hD_A1
  change Bmem shFac shFac_val at hmem_shFac
  change Bmem dFac1 dFac1_val at hmem_dFac1
  change 0 < sFac1_val at hsFac1_pos
  change 4 * qt0 * sFac1_val ≤
    Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd at hSp_A
  change ∀ (num_val : ℝ),
    shFac.pos = true →
      dFac1.nonneg = true →
        num_val ≤ dFac1_val * sFac1_val →
          b.muR < klo_val * cL_real ^ 2 * num_val / shFac_val ^ 2 →
            b.muR * s_real qd ^ 2 * sh_twoPt qp0 qp1 ^ 2 ≤
              D_twoPt qp0 qp1 qd *
                (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd)
  intro num_val hshPosB hdFacNnB hnum_le hmu_lt
  have hshFac_pos : 0 < shFac_val := B.pos_sound hshPosB hmem_shFac
  have hdFac1_nn : 0 ≤ dFac1_val := B.nonneg_sound hdFacNnB hmem_dFac1
  have hsh_A := reg2_sh_methodA hqr0 hqr1 hqt0_pos hqt0_64 hcqs_bd
  have hsh_le : sh_twoPt qp0 qp1 ≤ qt0 * (1 - qr) * shFac_val / cL_real := by
    rw [le_div_iff₀ cL_real_pos, mul_comm]; exact hsh_A
  have hsh2_le : (sh_twoPt qp0 qp1) ^ 2 ≤ qt0 ^ 2 * (1 - qr) ^ 2 * shFac_val ^ 2 / cL_real
    ^ 2 := by
    calc (sh_twoPt qp0 qp1) ^ 2
        ≤ (qt0 * (1 - qr) * shFac_val / cL_real) ^ 2 := pow_le_pow_left₀ hsh_nn hsh_le 2
      _ = qt0 ^ 2 * (1 - qr) ^ 2 * shFac_val ^ 2 / cL_real ^ 2 := by ring
  have hprod_D_Sp :
      4 * qd * (1 - qd) * qt0 ^ 2 * (1 - qr) ^ 2 * (dFac1_val * sFac1_val) ≤
      D_twoPt qp0 qp1 qd * (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) := by
    have hD_lo' : qd * (1 - qd) * qt0 * (1 - qr) ^ 2 * dFac1_val ≤ D_twoPt qp0 qp1 qd :=
      hD_A1
    have hlhs_nn : 0 ≤ qd * (1 - qd) * qt0 * (1 - qr) ^ 2 * dFac1_val :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hqd0.le (by linarith only [hqd2]))
        hqt0_pos.le)
        (sq_nonneg _)) hdFac1_nn
    calc 4 * qd * (1 - qd) * qt0 ^ 2 * (1 - qr) ^ 2 * (dFac1_val * sFac1_val)
        = (qd * (1 - qd) * qt0 * (1 - qr) ^ 2 * dFac1_val) * (4 * qt0 * sFac1_val) := by
          ring
      _ ≤ D_twoPt qp0 qp1 qd * (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) :=
          mul_le_mul hD_lo' hSp_A (mul_pos (mul_pos (by norm_num) hqt0_pos) hsFac1_pos).le
            hD_nn
  set lb_val := ((klo_val * cL_real ^ 2) * num_val) / shFac_val ^ 2
  have hlb_pos : 0 ≤ lb_val := (hb.mu_pos.trans hmu_lt).le
  calc b.muR * (s_real qd) ^ 2 * (sh_twoPt qp0 qp1) ^ 2
      ≤ lb_val * (s_real qd) ^ 2 * (sh_twoPt qp0 qp1) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmu_lt.le (sq_nonneg _))
          (sq_nonneg _)
    _ ≤ lb_val * (4 * qd * (1 - qd) / klo_val) *
        (qt0 ^ 2 * (1 - qr) ^ 2 * shFac_val ^ 2 / cL_real ^ 2) := by
        have h1 : 0 ≤ 4 * qd * (1 - qd) / klo_val :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hqd0.le) (by linarith only
            [hqd2])) hklo_pos.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs2_le hlb_pos) hsh2_le
          (sq_nonneg _) (mul_nonneg hlb_pos h1)
    _ = 4 * qd * (1 - qd) * qt0 ^ 2 * (1 - qr) ^ 2 * num_val := by
        dsimp only [lb_val]
        have hk_ne := hklo_pos.ne'
        have hcL_ne := cL_real_pos.ne'
        have hsh_ne := hshFac_pos.ne'
        field_simp [hk_ne, hcL_ne, hsh_ne]
    _ ≤ 4 * qd * (1 - qd) * qt0 ^ 2 * (1 - qr) ^ 2 * (dFac1_val * sFac1_val) :=
        mul_le_mul_of_nonneg_left hnum_le
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hqd0.le)
            (by linarith only [hqd2])) (sq_nonneg _)) (sq_nonneg _))
    _ ≤ D_twoPt qp0 qp1 qd * (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) :=
        hprod_D_Sp

private theorem differenceEvaluatorEnclosure (p0 p1 : ℝ) (_hp : 63 / 64 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1)
    (r0 r1 t0a t0b dhS : B) (qr qt0 : ℝ) (hqr0 : 0 ≤ qr) (hqt0_pos : 0 < qt0)
    (hr0_nn : 0 ≤ r0.mid) (hqr_lo : r0.mid ≤ qr) (hqr_hi : qr ≤ r1.mid)
    (hqt0_lo : t0a.mid ≤ qt0) (hqt0_hi : qt0 ≤ t0b.mid) (hdh_pos : 0 < dhS.mid)
    (hdh2 : dhS.mid ≤ 1 / 2) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    ∀ (_hqp0_pos : 0 < qp0),
    ∀ (_hqp01 : qp0 < qp1),
    ∀ (_hqp1_le1 : qp1 ≤ 1),
    ∀ (_hmem_r0 : Bmem r0 r0.mid),
    ∀ (_hmem_r1 : Bmem r1 r1.mid),
    ∀ (_hmem_t0a : Bmem t0a t0a.mid),
    ∀ (_hmem_t0b : Bmem t0b t0b.mid),
    ∀ (_hmem_dh : Bmem dhS dhS.mid),
    ∀ (_ht0a_pos : 0 < t0a.mid),
    ∀ (kdPq : B),
    ∀ (_hkdPq_eq : KdAbArb ((B.one.sub t0b.sq).hull (B.one.sub t0a.sq))
        ((B.one.sub (r1.mul t0b).sq).hull (B.one.sub (r0.mul t0a).sq)) dhS =
      kdPq),
    Bmem kdPq (Kd_real dhS.mid qp0 qp1) := by
  intro qp0 qp1 hqp0_pos hqp01 hqp1_le1 hmem_r0 hmem_r1 hmem_t0a hmem_t0b hmem_dh ht0a_pos kdPq
    hkdPq_eq
  rw [← hkdPq_eq]
  have hp0_lo : 1 - t0b.mid ^ 2 ≤ qp0 := by
    have hp := pow_le_pow_left₀ hqt0_pos.le hqt0_hi 2
    dsimp only [qp0]; linarith only [hp]
  have hp0_hi : qp0 ≤ 1 - t0a.mid ^ 2 := by
    have hp := pow_le_pow_left₀ ht0a_pos.le hqt0_lo 2
    dsimp only [qp0]; linarith only [hp]
  have hp1_lo : 1 - (r1.mid * t0b.mid) ^ 2 ≤ qp1 := by
    have hle : (qr * qt0) ^ 2 ≤ (r1.mid * t0b.mid) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hqr0 hqt0_pos.le)
        (mul_le_mul hqr_hi hqt0_hi hqt0_pos.le (hqr0.trans hqr_hi)) 2
    have he : qr ^ 2 * qt0 ^ 2 = (qr * qt0) ^ 2 := by ring
    dsimp only [qp1]; linarith only [hle, he]
  have hp1_hi : qp1 ≤ 1 - (r0.mid * t0a.mid) ^ 2 := by
    have hle : (r0.mid * t0a.mid) ^ 2 ≤ (qr * qt0) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr0_nn ht0a_pos.le)
        (mul_le_mul hqr_lo hqt0_lo ht0a_pos.le hqr0) 2
    have he : qr ^ 2 * qt0 ^ 2 = (qr * qt0) ^ 2 := by ring
    dsimp only [qp1]; linarith only [hle, he]
  exact Bmem_KdAbArb
    (Bmem_hull (Bmem_sub Bmem_one (Bmem_sq hmem_t0b)) (Bmem_sub Bmem_one (Bmem_sq
      hmem_t0a))
      ⟨le_trans (min_le_left _ _) hp0_lo, le_trans hp0_hi (le_max_right _ _)⟩)
    (Bmem_hull (Bmem_sub Bmem_one (Bmem_sq (Bmem_mul hmem_r1 hmem_t0b)))
      (Bmem_sub Bmem_one (Bmem_sq (Bmem_mul hmem_r0 hmem_t0a)))
      ⟨le_trans (min_le_left _ _) hp1_lo, le_trans hp1_hi (le_max_right _ _)⟩)
    hmem_dh hqp0_pos.le hqp01.le hqp1_le1 hdh_pos.le hdh2

private theorem secondMethodRemainderEnclosure (b : BandSpec)
    (_h2 : C2Cover
      (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
        (B.one.add (B.two.mul (b.al.toB.mul (B.one.sub b.al.toB)).sqrt)))
      B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall) (r0 t0a t0b dhS : B)
    (qr qt0 qd : ℝ) (hqr1 : qr < 1) (hqt0_pos : 0 < qt0) (hqd0 : 0 < qd) (hr0_nn : 0 ≤ r0.mid)
    (ht0b_8 : t0b.mid ≤ 1 / 8) (hqr_lo : r0.mid ≤ qr) (hqt0_lo : t0a.mid ≤ qt0)
    (hqt0_hi : qt0 ≤ t0b.mid) (hqd_dh : qd ≤ dhS.mid) (hdh_lt16 : dhS.mid < 1 / 16)
    (hqd2 : qd ≤ 1 / 2) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    let qz : ℝ := qp1 - qp0;
    ∀ (_hmem_r0 : Bmem r0 r0.mid),
    ∀ (_hmem_t0a : Bmem t0a t0a.mid),
    ∀ (_hmem_t0b : Bmem t0b t0b.mid),
    ∀ (_ht0a_pos : 0 < t0a.mid),
    ∀ (kd : B),
    ∀ (kdPq : B),
    ∀ (w0w : B),
    ∀ (rem1_raw : B),
    ∀ (rem2_raw : B),
    ∀ (_hrem2_eq : ((t0b.mul t0b.sq).mul w0w.upperBall).div (B.two.mul (r0.mul t0a)) =
      rem2_raw),
    ∀ (remUse : B),
    ∀ (_hremUse_eq : (if r0.pos = true then rem1_raw.upperBall.min rem2_raw.upperBall
      else rem1_raw.upperBall) =
      remUse),
    ∀ (dPol : B),
    ∀ (_hok_dPol : dPol.ok = true),
    ∀ (_hok_kd : kd.ok = true),
    ∀ (_hok_kdPq : kdPq.ok = true),
    ∀ (_hok_remUse : remUse.ok = true),
    ∀ (_hw0w_nn : 0 ≤ w0w.ubOf),
    ∀ (_hw0w_bd : ∀ t ∈ Set.Ioo (qr * qt0) qt0, w0_kern t ≤ w0w.ubOf),
    ∀ (_hmem_kd : Bmem kd (Kd_real dhS.mid (qr ^ 2) 1)),
    ∀ (_hmem_kdPq : Bmem kdPq (Kd_real dhS.mid qp0 qp1)),
    ∀ (_hrem1_ub : w0w.ubOf * t0b.mid ^ 2 / ((1 - dhS.mid) * (1 + r0.mid)) ≤ rem1_raw.ubOf),
    ∃ remUse_val,
      Bmem remUse remUse_val ∧
        dPol.ok = true ∧
          qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) *
              (4 * kd.lbOf + 4 * t0a.mid ^ 3 * kdPq.lbOf - remUse_val) ≤
            D_twoPt qp0 qp1 qd := by
  intro qp0 qp1 qz hmem_r0 hmem_t0a hmem_t0b ht0a_pos kd kdPq w0w rem1_raw rem2_raw hrem2_eq
    remUse hremUse_eq dPol hok_dPol hok_kd hok_kdPq hok_remUse hw0w_nn hw0w_bd hmem_kd hmem_kdPq
    hrem1_ub
  have hfac_nn : 0 ≤ qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) :=
    mul_nonneg (mul_nonneg hqd0.le (by linarith only [hqd2]))
      (div_nonneg (sq_nonneg _) (pow_pos hqt0_pos 3).le)
  have hD_rem1 := reg2_D_methodB hr0_nn hqr_lo hqr1 ht0a_pos hqt0_lo hqt0_hi ht0b_8
    hqd0 hqd_dh hdh_lt16 hw0w_nn hw0w_bd
    (lbOf_le_of_ok hmem_kd hok_kd) (lbOf_le_of_ok hmem_kdPq hok_kdPq) (Or.inl rfl)
  rw [← hremUse_eq]
  by_cases hr0p : B.pos r0 = true
  · rw [ite_eq_left hr0p]
    have hr0_pos : 0 < r0.mid := B.pos_sound hr0p hmem_r0
    have hok_rem2 : rem2_raw.ok = true := by
      have h1 := hok_remUse; rw [← hremUse_eq, ite_eq_left hr0p, B.ok_min] at h1
      have h2 := (band_eq_true_iff.mp h1).2; rwa [B.ok_upperBall] at h2
    have hmem_rem2 : Bmem rem2_raw (((t0b.mid * t0b.mid ^ 2) * w0w.ubOf) / (2 * (r0.mid
      * t0a.mid))) := by
      rw [← hrem2_eq]
      exact Bmem_div
        (Bmem_mul (Bmem_mul hmem_t0b (Bmem_sq hmem_t0b)) (Bmem_upperBall_ubOf _))
        (Bmem_mul Bmem_two (Bmem_mul hmem_r0 hmem_t0a))
    have hrem2_ub : t0b.mid ^ 3 * w0w.ubOf / (2 * r0.mid * t0a.mid) ≤ rem2_raw.ubOf :=
      by
      have heq : t0b.mid ^ 3 * w0w.ubOf / (2 * r0.mid * t0a.mid) =
          ((t0b.mid * t0b.mid ^ 2) * w0w.ubOf) / (2 * (r0.mid * t0a.mid)) := by ring
      rw [heq]; exact le_ubOf_of_ok hmem_rem2 hok_rem2
    have hD_rem2 := reg2_D_methodB hr0_nn hqr_lo hqr1 ht0a_pos hqt0_lo hqt0_hi ht0b_8
      hqd0 hqd_dh hdh_lt16 hw0w_nn hw0w_bd
      (lbOf_le_of_ok hmem_kd hok_kd) (lbOf_le_of_ok hmem_kdPq hok_kdPq) (Or.inr
        ⟨hr0_pos, rfl⟩)
    refine ⟨min rem1_raw.ubOf rem2_raw.ubOf,
      Bmem_min (Bmem_upperBall_ubOf _) (Bmem_upperBall_ubOf _), hok_dPol, ?_⟩
    rcases min_cases rem1_raw.ubOf rem2_raw.ubOf with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hrem1_ub]) hfac_nn).trans
        hD_rem1
    · rw [hm]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hrem2_ub]) hfac_nn).trans
        hD_rem2
  · rw [ite_eq_right hr0p]
    refine ⟨rem1_raw.ubOf, Bmem_upperBall_ubOf _, hok_dPol, ?_⟩
    exact (mul_le_mul_of_nonneg_left (by linarith only [hrem1_ub]) hfac_nn).trans
      hD_rem1

private theorem secondMethodPairLowerBound (b : BandSpec) (r0 r1 t0a t0b : B) (qr qt0 : ℝ)
    (hqr0 : 0 ≤ qr) (hqt0_pos : 0 < qt0) (hqt0_8 : qt0 ≤ 1 / 8) (hr0_nn : 0 ≤ r0.mid)
    (hr1_le1 : r1.mid ≤ 1) (ht0a_nn : 0 ≤ t0a.mid) (ht0b_8 : t0b.mid ≤ 1 / 8)
    (hqr_lo : r0.mid ≤ qr) (hqr_hi : qr ≤ r1.mid) (hqt0_lo : t0a.mid ≤ qt0)
    (hqt0_hi : qt0 ≤ t0b.mid) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    ∀ (_hal_pos : 0 < b.alR),
    ∀ (_hal_lt1 : b.alR < 1),
    ∀ (_hmem_r1 : Bmem r1 r1.mid),
    ∀ (_hmem_t0b : Bmem t0b t0b.mid),
    ∀ (_hok_gRt : (gtildeVal (r1.mul t0b)).ok = true),
    ∀ (_hok_gT : (gtildeVal t0b).ok = true),
    let sPol_val : ℝ := b.alR * r0.mid * (gtildeVal (r1.mul t0b)).lbOf +
      (1 - b.alR) * (gtildeVal t0b).lbOf;
    qt0 * sPol_val ≤ Spair_twoPt b.alR qp0 qp1 := by
  intro qp0 qp1 hal_pos hal_lt1 hmem_r1 hmem_t0b hok_gRt hok_gT sPol_val
  have hr1t0b_8 : r1.mid * t0b.mid ≤ 1 / 8 := by
    calc r1.mid * t0b.mid ≤ 1 * (1 / 8) :=
          mul_le_mul hr1_le1 ht0b_8 (ht0a_nn.trans (hqt0_lo.trans hqt0_hi)) zero_le_one
      _ = 1 / 8 := one_mul _
  have hqrt0_le : qr * qt0 ≤ r1.mid * t0b.mid :=
    mul_le_mul hqr_hi hqt0_hi hqt0_pos.le (hqr0.trans hqr_hi)
  have hgRt_lb : (gtildeVal (B.mul r1 t0b)).lbOf ≤ gtilde_kern (qr * qt0) := by
    have hm := Bmem_gtildeVal (Bmem_mul hmem_r1 hmem_t0b)
      (mul_nonneg (hqr0.trans hqr_hi) (ht0a_nn.trans (hqt0_lo.trans hqt0_hi)))
      (hr1t0b_8.trans (by norm_num))
    exact (lbOf_le_of_ok hm hok_gRt).trans
      (gtilde_strictAntiOn.antitoneOn
        ⟨mul_nonneg hqr0 hqt0_pos.le, hqrt0_le.trans hr1t0b_8⟩
        ⟨mul_nonneg (hqr0.trans hqr_hi) (ht0a_nn.trans (hqt0_lo.trans hqt0_hi)),
          hr1t0b_8⟩
        hqrt0_le)
  have hgT_lb : (gtildeVal t0b).lbOf ≤ gtilde_kern qt0 := by
    have hm := Bmem_gtildeVal hmem_t0b (hqt0_pos.le.trans hqt0_hi) (ht0b_8.trans (by
      norm_num))
    exact (lbOf_le_of_ok hm hok_gT).trans
      (gtilde_strictAntiOn.antitoneOn
        ⟨hqt0_pos.le, hqt0_8⟩ ⟨hqt0_pos.le.trans hqt0_hi, ht0b_8⟩ hqt0_hi)
  have hgRt_pos := gtilde_pos_on (mul_nonneg hqr0 hqt0_pos.le) (hqrt0_le.trans hr1t0b_8)
  have ht1 := mul_le_mul_of_nonneg_right_val
    (mul_nonneg hal_pos.le hr0_nn)
    (mul_le_mul_of_nonneg_left hqr_lo hal_pos.le)
    hgRt_lb hgRt_pos.le
  have ht2 : (1 - b.alR) * (gtildeVal t0b).lbOf ≤ (1 - b.alR) * gtilde_kern qt0 :=
    mul_le_mul_of_nonneg_left hgT_lb (by linarith only [hal_lt1])
  unfold Spair_twoPt
  have hqp1_eq : qp1 = 1 - (qr * qt0) ^ 2 := by dsimp only [qp1]; ring
  rw [hqp1_eq, G_kern_corner_one (mul_nonneg hqr0 hqt0_pos.le) ((hqrt0_le.trans
    hr1t0b_8).trans (by norm_num)),
      G_kern_corner_one hqt0_pos.le (hqt0_8.trans (by norm_num))]
  have hlin : sPol_val ≤ (b.alR * qr) * gtilde_kern (qr * qt0) + (1 - b.alR) *
    gtilde_kern qt0 := by
    dsimp only [sPol_val]; linarith only [ht1, ht2]
  calc qt0 * sPol_val
      ≤ qt0 * ((b.alR * qr) * gtilde_kern (qr * qt0) + (1 - b.alR) * gtilde_kern qt0) :=
        mul_le_mul_of_nonneg_left hlin hqt0_pos.le
    _ = b.alR * (qr * qt0 * gtilde_kern (qr * qt0)) + (1 - b.alR) * (qt0 * gtilde_kern
      qt0) := by ring

private theorem secondMethodLambdaEnclosure (b : BandSpec)
    (_h2 : C2Cover
      (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
        (B.one.add (B.two.mul (b.al.toB.mul (B.one.sub b.al.toB)).sqrt)))
      B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall) (p0 p1 : ℝ)
    (_hp : 63 / 64 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1) (r1 t0a dlS : B) (qr qt0 qd : ℝ) (hqr0 : 0 ≤ qr)
    (hqt0_pos : 0 < qt0) (hqd0 : 0 < qd) (hr1_le1 : r1.mid ≤ 1) (hqr_hi : qr ≤ r1.mid)
    (hdl_qd : dlS.mid ≤ qd) (hqd2 : qd ≤ 1 / 2) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    let qz : ℝ := qp1 - qp0;
    ∀ (_hqr2_lt1 : qr ^ 2 < 1),
    ∀ (_hD_nn : 0 ≤ D_twoPt qp0 qp1 qd),
    ∀ (_hlam_pos : 0 < b.lamR),
    ∀ (_hmem_r1 : Bmem r1 r1.mid),
    ∀ (_hmem_dl : Bmem dlS dlS.mid),
    ∀ (kd : B),
    ∀ (kdPq : B),
    ∀ (dPol : B),
    ∀ (lamPol : B),
    ∀ (_hlamPol_eq : (if dlS.exactEq B.zero = true then B.zero
      else
        ((b.lam.toB.mul dlS).mul (B.one.sub dlS)).mul
          ((B.one.sub r1.sq).sq.mul dPol)) =
      lamPol),
    ∀ (remUse_val : ℝ),
    let dPol_val : ℝ := 4 * kd.lbOf + 4 * (t0a.mid * t0a.mid ^ 2) * kdPq.lbOf - remUse_val;
    ∀ (_hmem_dPol : Bmem dPol dPol_val),
    ∀ (_hdPol_pos : 0 < dPol_val),
    ∀ (_hD_pol_bound : qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) * dPol_val ≤ D_twoPt qp0 qp1 qd),
    ∃ lamPol_val,
      Bmem lamPol lamPol_val ∧ qt0 * lamPol_val ≤ b.lamR * D_twoPt qp0 qp1 qd := by
  intro qp0 qp1 qz hqr2_lt1 hD_nn hlam_pos hmem_r1 hmem_dl kd kdPq dPol lamPol hlamPol_eq
    remUse_val dPol_val hmem_dPol hdPol_pos hD_pol_bound
  rw [← hlamPol_eq]
  by_cases hdz : B.exactEq dlS B.zero = true
  · rw [ite_eq_left hdz]
    exact ⟨0, Bmem_zero, by rw [mul_zero]; exact mul_nonneg hlam_pos.le hD_nn⟩
  · rw [ite_eq_right hdz]
    refine ⟨((b.lamR * dlS.mid) * (1 - dlS.mid)) * ((1 - r1.mid ^ 2) ^ 2 * dPol_val),
      Bmem_mul (Bmem_mul (Bmem_mul (Bmem_RatPair_toB b.lam) hmem_dl) (Bmem_sub Bmem_one
        hmem_dl))
        (Bmem_mul (Bmem_sq (Bmem_sub Bmem_one (Bmem_sq hmem_r1))) hmem_dPol), ?_⟩
    have hdl_le : b.lamR * (dlS.mid * (1 - dlS.mid)) ≤ b.lamR * (qd * (1 - qd)) :=
      mul_le_mul_of_nonneg_left (dl_one_sub_dl_le_d_one_sub_d hdl_qd hqd0.le hqd2)
        hlam_pos.le
    have hr_sq_le : (1 - r1.mid ^ 2) ^ 2 * dPol_val ≤ (1 - qr ^ 2) ^ 2 * dPol_val := by
      have h1 : 0 ≤ 1 - r1.mid ^ 2 := by nlinarith only [hqr0, hqr_hi, hr1_le1]
      have h2 : 1 - r1.mid ^ 2 ≤ 1 - qr ^ 2 := by
        have hp := pow_le_pow_left₀ hqr0 hqr_hi 2
        linarith only [hp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) hdPol_pos.le
    have hp := mul_le_mul_of_nonneg_right_val
      (mul_nonneg (sq_nonneg _) hdPol_pos.le) hr_sq_le hdl_le
      (mul_nonneg hlam_pos.le (mul_nonneg hqd0.le (by linarith only [hqd2])))
    have hqz_eq : qz = qt0 ^ 2 * (1 - qr ^ 2) := by dsimp only [qz, qp0, qp1]; ring
    calc qt0 * (((b.lamR * dlS.mid) * (1 - dlS.mid)) * ((1 - r1.mid ^ 2) ^ 2 *
      dPol_val))
        = qt0 * (((1 - r1.mid ^ 2) ^ 2 * dPol_val) * (b.lamR * (dlS.mid * (1 -
          dlS.mid)))) := by ring
      _ ≤ qt0 * (((1 - qr ^ 2) ^ 2 * dPol_val) * (b.lamR * (qd * (1 - qd)))) :=
          mul_le_mul_of_nonneg_left hp hqt0_pos.le
      _ = b.lamR * (qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) * dPol_val) := by
          rw [hqz_eq]; have ht_ne := hqt0_pos.ne'; field_simp [ht_ne]
      _ ≤ b.lamR * D_twoPt qp0 qp1 qd :=
          mul_le_mul_of_nonneg_left hD_pol_bound hlam_pos.le

private theorem firstMethodIntervalComparison (b : BandSpec) (hb : b.Valid)
    (r0 r1 t0a t0b dlS dhS : B) (tag : ℕ) (qr qt0 qd : ℝ)
    (hLeaf : (if (tag == 0) = true then
        band
          (B.one.sub
              (((fastCT0Small.cqLo.div B.two).mul (t0a.hull t0b)).mul
                (B.one.add (r0.hull r1)))).pos
          (band
            (((B.four.mul (B.one.add (r0.hull r1)).sq).mul
                    (KdRArb (r0.hull r1) dhS)).sub
                (((fastCT0Small.w0Hi.mul (t0a.hull t0b).sq).mul
                      (B.one.add (r0.hull r1))).div
                  (B.one.sub dhS))).nonneg
            (b.mu.toB.lt
              ((((KOdeArb dlS).mul cL.sq).mul
                    ((((B.four.mul (B.one.add (r0.hull r1)).sq).mul
                              (KdRArb (r0.hull r1) dhS)).sub
                          (((fastCT0Small.w0Hi.mul (t0a.hull t0b).sq).mul
                                (B.one.add (r0.hull r1))).div
                            (B.one.sub dhS))).mul
                      ((((b.al.toB.mul (r0.hull r1)).add
                                (B.one.sub b.al.toB)).mul
                            (B.one.sub
                              (fastCT0Small.cgHi.mul (t0a.hull t0b)))).add
                        (if
                            (if dlS.exactEq B.zero = true then B.zero
                                else
                                  (((b.lam.toB.mul dlS).mul
                                            (B.one.sub dlS)).mul
                                        ((B.one.sub (r0.hull r1).sq).sq.mul
                                          (KdRArb (r0.hull r1) dhS))).sub
                                    ((((b.lam.toB.mul fastCT0Small.w0Hi).mul
                                              (dhS.mul (t0a.hull t0b).sq)).mul
                                          ((B.one.add (r0.hull r1)).mul
                                            (B.one.sub (r0.hull r1)).sq)).div
                                      B.four)).nonneg =
                              true then
                          if dlS.exactEq B.zero = true then B.zero
                          else
                            (((b.lam.toB.mul dlS).mul (B.one.sub dlS)).mul
                                  ((B.one.sub (r0.hull r1).sq).sq.mul
                                    (KdRArb (r0.hull r1) dhS))).sub
                              ((((b.lam.toB.mul fastCT0Small.w0Hi).mul
                                        (dhS.mul (t0a.hull t0b).sq)).mul
                                    ((B.one.add (r0.hull r1)).mul
                                      (B.one.sub (r0.hull r1)).sq)).div
                                B.four)
                        else B.zero)))).div
                (B.one.sub
                    (((fastCT0Small.cqLo.div B.two).mul (t0a.hull t0b)).mul
                      (B.one.add (r0.hull r1)))).sq)))
      else
        if r0.pos = true then
          band
            (B.one.sub
                (((fastCT0Small.cqLo.div B.two).mul (t0a.hull t0b)).mul
                  (B.one.add (r0.hull r1)))).pos
            (band
              (((B.four.mul (B.one.add (r0.hull r1)).sq).mul
                      (KdRArb (r0.hull r1) dhS)).sub
                  (((fastCT0Small.w0Hi.mul (t0a.hull t0b).sq).mul
                        (B.one.add (r0.hull r1))).div
                    (B.one.sub dhS))).nonneg
              (b.mu.toB.lt
                ((((KOdeArb dlS).mul cL.sq).mul
                      (((((B.one.div
                                        (((B.one.add
                                                  (B.one.add
                                                      (((dhS.mul
                                                                (B.one.sub
                                                                  dhS)).mul
                                                            (B.one.sub
                                                                r0.sq).sq).div
                                                        r0.sq)).sqrt).div
                                              B.two).mul
                                          ((B.one.add
                                                (B.one.add
                                                    (((B.one.add
                                                                (((dhS.mul
                                                                          (B.one.sub
                                                                            dhS)).mul
                                                                      (B.one.sub
                                                                          r0.sq).sq).div
                                                                  r0.sq)).sqrt.sub
                                                          B.one).div
                                                      B.two)).sqrt).div
                                            B.two))).mul
                                    (B.one.add
                                      (B.two.mul
                                        (b.al.toB.mul
                                            (B.one.sub b.al.toB)).sqrt))).mul
                                (B.one.sub
                                  (fastCT0Small.cgHi.mul (t0a.hull t0b)))).sub
                            ((((fastCT0Small.w0Hi.mul (t0a.hull t0b).sq).mul
                                      (B.one.add (r0.hull r1))).mul
                                  ((b.al.toB.mul (r0.hull r1)).add
                                    (B.one.sub b.al.toB))).div
                              (B.one.sub dhS))).add
                        ((((B.four.mul (B.one.add (r0.hull r1)).sq).mul
                                  (KdRArb (r0.hull r1) dhS)).sub
                              (((fastCT0Small.w0Hi.mul (t0a.hull t0b).sq).mul
                                    (B.one.add (r0.hull r1))).div
                                (B.one.sub dhS))).mul
                          (if
                              (if dlS.exactEq B.zero = true then B.zero
                                  else
                                    (((b.lam.toB.mul dlS).mul
                                              (B.one.sub dlS)).mul
                                          ((B.one.sub (r0.hull r1).sq).sq.mul
                                            (KdRArb (r0.hull r1) dhS))).sub
                                      ((((b.lam.toB.mul fastCT0Small.w0Hi).mul
                                                (dhS.mul
                                                  (t0a.hull t0b).sq)).mul
                                            ((B.one.add (r0.hull r1)).mul
                                              (B.one.sub
                                                  (r0.hull r1)).sq)).div
                                        B.four)).nonneg =
                                true then
                            if dlS.exactEq B.zero = true then B.zero
                            else
                              (((b.lam.toB.mul dlS).mul (B.one.sub dlS)).mul
                                    ((B.one.sub (r0.hull r1).sq).sq.mul
                                      (KdRArb (r0.hull r1) dhS))).sub
                                ((((b.lam.toB.mul fastCT0Small.w0Hi).mul
                                          (dhS.mul (t0a.hull t0b).sq)).mul
                                      ((B.one.add (r0.hull r1)).mul
                                        (B.one.sub (r0.hull r1)).sq)).div
                                  B.four)
                          else B.zero)))).div
                  (B.one.sub
                      (((fastCT0Small.cqLo.div B.two).mul (t0a.hull t0b)).mul
                        (B.one.add (r0.hull r1)))).sq)))
        else false) =
      true) (hqr0 : 0 ≤ qr) (hqr1 : qr < 1) (hqt0_pos : 0 < qt0) (hqd0 : 0 < qd)
    (hqr_lo : r0.mid ≤ qr) (hdl_qd : dlS.mid ≤ qd) (hdh_lt16 : dhS.mid < 1 / 16)
    (hdh_pos : 0 < dhS.mid) (hqd2 : qd ≤ 1 / 2) (hdh2 : dhS.mid ≤ 1 / 2) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    ∀ (_hqr2_lt1 : qr ^ 2 < 1),
    ∀ (_hD_nn : 0 ≤ D_twoPt qp0 qp1 qd),
    ∀ (_hsh_nn : 0 ≤ sh_twoPt qp0 qp1),
    ∀ (_hal_pos : 0 < b.alR),
    ∀ (_hal_lt1 : b.alR < 1),
    ∀ (_hlam_pos : 0 < b.lamR),
    ∀ (_hmem_r0 : Bmem r0 r0.mid),
    ∀ (_hmem_dl : Bmem dlS dlS.mid),
    ∀ (_hmem_dh : Bmem dhS dhS.mid),
    ∀ (_hmem_rIv : Bmem (r0.hull r1) qr),
    ∀ (_hmem_t0Iv : Bmem (t0a.hull t0b) qt0),
    ∀ (klo_val : ℝ),
    ∀ (_hmem_klo : Bmem (KOdeArb dlS) klo_val),
    ∀ (_hklo_pos : 0 < klo_val),
    ∀ (_hs2_le : s_real qd ^ 2 ≤ 4 * qd * (1 - qd) / klo_val),
    ∀ (_hqt0_64 : qt0 ≤ 1 / 64),
    ∀ (w0s_ub : ℝ),
    ∀ (_hmem_w0s : Bmem fastCT0Small.w0Hi w0s_ub),
    ∀ (_hw0s_pos : 0 < w0s_ub),
    ∀ (cgs_ub : ℝ),
    ∀ (_hmem_cgs : Bmem fastCT0Small.cgHi cgs_ub),
    ∀ (_hcgs_pos : 0 < cgs_ub),
    ∀ (_hcg_lt1 : 0 < 1 - cgs_ub * (1 / 64)),
    ∀ (_hcgs_bd : ∀ t ∈ Set.Icc 0 (1 / 64), cg_kern t ≤ cgs_ub),
    ∀ (cqs_lb : ℝ),
    ∀ (_hmem_cqs : Bmem fastCT0Small.cqLo cqs_lb),
    ∀ (_hcqs_bd : ∀ t ∈ Set.Icc 0 (1 / 64), cqs_lb ≤ cq_kern t),
    ∀ (_hmem_kd : Bmem (KdRArb (r0.hull r1) dhS) (Kd_real dhS.mid (qr ^ 2) 1)),
    ∀ (_hD_A1 : qd * (1 - qd) * qt0 * (1 - qr) ^ 2 *
        (4 * (1 + qr) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
          w0s_ub * qt0 ^ 2 * (1 + qr) / (1 - dhS.mid)) ≤
      D_twoPt (1 - qt0 ^ 2) (1 - qr ^ 2 * qt0 ^ 2) qd),
    ∀ (_hD_A2 : qd * (1 - qd) * (1 - qr ^ 2) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 -
        w0s_ub * dhS.mid * qt0 ^ 2 * (1 + qr) * (1 - qr) ^ 2 / 4 ≤
      D_twoPt (1 - qt0 ^ 2) (1 - qr ^ 2 * qt0 ^ 2) qd / (4 * qt0)),
    b.muR * s_real qd ^ 2 * sh_twoPt qp0 qp1 ^ 2 ≤
      D_twoPt qp0 qp1 qd *
        (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) := by
  intro qp0 qp1 hqr2_lt1 hD_nn hsh_nn hal_pos hal_lt1 hlam_pos hmem_r0 hmem_dl hmem_dh hmem_rIv
    hmem_t0Iv klo_val hmem_klo hklo_pos hs2_le hqt0_64 w0s_ub hmem_w0s hw0s_pos cgs_ub hmem_cgs
    hcgs_pos hcg_lt1 hcgs_bd cqs_lb hmem_cqs hcqs_bd hmem_kd hD_A1 hD_A2
  -- `lamB` enclosure and bound `0 ≤ lamB_val ≤ lam * D_twoPt / (4 * qt0)`
  generalize hlamBRaw_eq :
    (if B.exactEq dlS B.zero then B.zero
     else B.sub
       (B.mul (B.mul (B.mul b.lam.toB dlS) (B.sub B.one dlS))
         (B.mul (B.sq (B.sub B.one (B.sq (B.hull r0 r1)))) (KdRArb (B.hull r0 r1) dhS)))
       (B.div
         (B.mul (B.mul (B.mul b.lam.toB fastCT0Small.w0Hi) (B.mul dhS (B.sq (B.hull t0a
           t0b))))
           (B.mul (B.add B.one (B.hull r0 r1)) (B.sq (B.sub B.one (B.hull r0 r1)))))
         B.four)) = lamBRaw at *
  generalize hlamB_eq : (if B.nonneg lamBRaw then lamBRaw else B.zero) = lamB at *
  have hlamB_ex : ∃ lamB_val : ℝ, Bmem lamB lamB_val ∧ 0 ≤ lamB_val ∧
      lamB_val ≤ b.lamR * D_twoPt qp0 qp1 qd / (4 * qt0) := by
    exact firstMethodLambdaEnclosure b r0 r1 t0a t0b dlS dhS qr qt0 qd hqt0_pos hqd0 hdl_qd
      hdh_pos hqd2 hdh2 hqr2_lt1 hD_nn hlam_pos hmem_dl hmem_dh hmem_rIv hmem_t0Iv w0s_ub
      hmem_w0s hmem_kd hD_A2 lamBRaw hlamBRaw_eq lamB hlamB_eq
  obtain ⟨lamB_val, hmem_lamB, hlamB_nn, hlamB_le⟩ := hlamB_ex
  -- Shared Method A real quantities `shFac`, `dFac1`, `alLin`, `cgFac`, `sFac1`
  set shFac_val := 1 - ((cqs_lb / 2) * qt0) * (1 + qr)
  set dFac1_val := (4 * (1 + qr) ^ 2) * Kd_real dhS.mid (qr ^ 2) 1 -
    ((w0s_ub * qt0 ^ 2) * (1 + qr)) / (1 - dhS.mid)
  set alLin_val := b.alR * qr + (1 - b.alR)
  set cgFac_val := 1 - cgs_ub * qt0
  set sFac1_val := alLin_val * cgFac_val + lamB_val
  generalize hshFac_eq : B.sub B.one (B.mul (B.mul (B.div fastCT0Small.cqLo B.two) (B.hull
    t0a t0b))
    (B.add B.one (B.hull r0 r1))) = shFac at *
  generalize hdFac1_eq : B.sub (B.mul (B.mul B.four (B.sq (B.add B.one (B.hull r0 r1))))
    (KdRArb (B.hull r0 r1) dhS))
    (B.div (B.mul (B.mul fastCT0Small.w0Hi (B.sq (B.hull t0a t0b))) (B.add B.one (B.hull r0
      r1)))
      (B.sub B.one dhS)) = dFac1 at *
  generalize halLin_eq : B.add (B.mul b.al.toB (B.hull r0 r1)) (B.sub B.one b.al.toB) = alLin
    at *
  generalize hcgFac_eq : B.sub B.one (B.mul fastCT0Small.cgHi (B.hull t0a t0b)) = cgFac at *
  have hmem_shFac : Bmem shFac shFac_val := by
    rw [← hshFac_eq]
    exact Bmem_sub Bmem_one
      (Bmem_mul (Bmem_mul (Bmem_div hmem_cqs Bmem_two) hmem_t0Iv)
        (Bmem_add Bmem_one hmem_rIv))
  have hmem_dFac1 : Bmem dFac1 dFac1_val := by
    rw [← hdFac1_eq]
    exact Bmem_sub
      (Bmem_mul (Bmem_mul Bmem_four (Bmem_sq (Bmem_add Bmem_one hmem_rIv))) hmem_kd)
      (Bmem_div
        (Bmem_mul (Bmem_mul hmem_w0s (Bmem_sq hmem_t0Iv)) (Bmem_add Bmem_one hmem_rIv))
        (Bmem_sub Bmem_one hmem_dh))
  have hmem_alLin : Bmem alLin alLin_val := by
    rw [← halLin_eq]
    exact Bmem_add (Bmem_mul (Bmem_RatPair_toB b.al) hmem_rIv)
      (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al))
  have hmem_cgFac : Bmem cgFac cgFac_val := by
    rw [← hcgFac_eq]; exact Bmem_sub Bmem_one (Bmem_mul hmem_cgs hmem_t0Iv)
  have hcgFac_pos : 0 < cgFac_val := by
    dsimp only [cgFac_val]
    have : cgs_ub * qt0 ≤ cgs_ub * (1 / 64) :=
      mul_le_mul_of_nonneg_left hqt0_64 hcgs_pos.le
    linarith only [hcg_lt1, this]
  have halLin_pos : 0 < alLin_val := by dsimp only [alLin_val]; nlinarith only [hal_pos,
    hal_lt1, hqr0]
  have hsFac1_pos : 0 < sFac1_val := add_pos_of_pos_of_nonneg (mul_pos halLin_pos hcgFac_pos)
    hlamB_nn
  have hSp_A : 4 * qt0 * sFac1_val ≤ Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd
    := by
    have hsp := reg2_Spair_methodA hal_pos hal_lt1 hqr0 hqr1 hqt0_pos hqt0_64 hcgs_pos hcgs_bd
    have hsum : sFac1_val ≤ (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) / (4 *
      qt0) := by
      rw [add_div]; dsimp only [sFac1_val, alLin_val, cgFac_val, qp0, qp1] at hsp ⊢
      linarith only [hsp, hlamB_le]
    rwa [le_div_iff₀ (mul_pos (by norm_num) hqt0_pos), mul_comm] at hsum
  -- Common final step once we have `num_val ≤ dFac1_val * sFac1_val` and `b.muR < klo_val *
  -- cL^2 * num_val / shFac_val^2`
  have hfinish_A : ∀ num_val : ℝ,
      B.pos shFac = true → B.nonneg dFac1 = true →
      num_val ≤ dFac1_val * sFac1_val →
      b.muR < ((klo_val * cL_real ^ 2) * num_val) / shFac_val ^ 2 →
      b.muR * (s_real qd) ^ 2 * (sh_twoPt qp0 qp1) ^ 2 ≤
        D_twoPt qp0 qp1 qd * (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) := by
    exact firstMethodConclude b hb dhS qr qt0 qd hqr0 hqr1 hqt0_pos hqd0 hqd2 hD_nn hsh_nn
      klo_val hklo_pos hs2_le hqt0_64 w0s_ub cgs_ub cqs_lb hcqs_bd lamB_val hD_A1 shFac dFac1
      hmem_shFac hmem_dFac1 hsFac1_pos hSp_A
  by_cases htag0 : (tag == 0) = true
  · -- Tag 0
    rw [ite_eq_left htag0] at hLeaf
    obtain ⟨hshPosB, hLeaf'⟩ := band_eq_true_iff.mp hLeaf
    obtain ⟨hdFacNnB, hmu_ltB⟩ := band_eq_true_iff.mp hLeaf'
    have hmem_lb := Bmem_div
      (Bmem_mul (Bmem_mul hmem_klo (Bmem_sq Bmem_cL))
        (Bmem_mul hmem_dFac1 (Bmem_add (Bmem_mul hmem_alLin hmem_cgFac) hmem_lamB)))
      (Bmem_sq hmem_shFac)
    exact hfinish_A (dFac1_val * sFac1_val) hshPosB hdFacNnB le_rfl
      (B.lt_sound hmu_ltB (Bmem_RatPair_toB b.mu) hmem_lb)
  · -- Tag 1 (`r0 > 0`, AM-GM numerator `num2 ≤ dFac1_val * sFac1_val` at `(qr, qt0)`)
    rw [ite_eq_right htag0] at hLeaf
    by_cases hr0_posB : B.pos r0 = true
    · rw [ite_eq_left hr0_posB] at hLeaf
      obtain ⟨hshPosB, hLeaf'⟩ := band_eq_true_iff.mp hLeaf
      obtain ⟨hdFacNnB, hmu_ltB⟩ := band_eq_true_iff.mp hLeaf'
      have hr0_pos : 0 < r0.mid := B.pos_sound hr0_posB hmem_r0
      set qHi_val := ((dhS.mid * (1 - dhS.mid)) * (1 - r0.mid ^ 2) ^ 2) / r0.mid ^ 2
      set sq1q_val := Real.sqrt (1 + qHi_val)
      set f1_val := (1 + sq1q_val) / 2
      set f2_val := (1 + Real.sqrt (1 + (sq1q_val - 1) / 2)) / 2
      set prodLo_val := 1 / (f1_val * f2_val)
      set c11_val := 1 + 2 * Real.sqrt (b.alR * (1 - b.alR))
      set remD_val := (((w0s_ub * qt0 ^ 2) * (1 + qr)) * alLin_val) / (1 - dhS.mid)
      set num2_val := ((prodLo_val * c11_val) * cgFac_val - remD_val) + dFac1_val * lamB_val
      have hmem_qHi := Bmem_div
        (Bmem_mul (Bmem_mul hmem_dh (Bmem_sub Bmem_one hmem_dh))
          (Bmem_sq (Bmem_sub Bmem_one (Bmem_sq hmem_r0))))
        (Bmem_sq hmem_r0)
      have hmem_sq1q := Bmem_sqrt (Bmem_add Bmem_one hmem_qHi)
      have hmem_f1 := Bmem_div (Bmem_add Bmem_one hmem_sq1q) Bmem_two
      have hmem_f2 := Bmem_div
        (Bmem_add Bmem_one (Bmem_sqrt (Bmem_add Bmem_one (Bmem_div (Bmem_sub hmem_sq1q
          Bmem_one) Bmem_two))))
        Bmem_two
      have hmem_prodLo := Bmem_div Bmem_one (Bmem_mul hmem_f1 hmem_f2)
      have hmem_c11 := Bmem_add Bmem_one
        (Bmem_mul Bmem_two (Bmem_sqrt (Bmem_mul (Bmem_RatPair_toB b.al) (Bmem_sub Bmem_one
          (Bmem_RatPair_toB b.al)))))
      have hmem_remD := Bmem_div
        (Bmem_mul (Bmem_mul (Bmem_mul hmem_w0s (Bmem_sq hmem_t0Iv)) (Bmem_add Bmem_one
          hmem_rIv)) hmem_alLin)
        (Bmem_sub Bmem_one hmem_dh)
      have hmem_num2 := Bmem_add
        (Bmem_sub (Bmem_mul (Bmem_mul hmem_prodLo hmem_c11) hmem_cgFac) hmem_remD)
        (Bmem_mul hmem_dFac1 hmem_lamB)
      have hmem_lb2 := Bmem_div
        (Bmem_mul (Bmem_mul hmem_klo (Bmem_sq Bmem_cL)) hmem_num2)
        (Bmem_sq hmem_shFac)
      have hamgm := reg2_amgm_bound hal_pos hal_lt1 hr0_pos hqr_lo hqr1 hdh_pos hdh2
      have hqHi_eq : dhS.mid * (1 - dhS.mid) * (1 - r0.mid ^ 2) ^ 2 / r0.mid ^ 2 = qHi_val :=
        rfl
      rw [hqHi_eq] at hamgm
      have hnum2_le : num2_val ≤ dFac1_val * sFac1_val := by
        have hm1 : (prodLo_val * c11_val) * cgFac_val ≤
            (4 * (1 + qr) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 * alLin_val) * cgFac_val :=
          mul_le_mul_of_nonneg_right hamgm hcgFac_pos.le
        have hremD_nn : 0 ≤ remD_val := by
          dsimp only [remD_val]
          exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw0s_pos.le (sq_nonneg _))
            (by linarith only [hqr0])) halLin_pos.le) (by linarith only [hdh_lt16])
        have hcg_le1 : cgFac_val ≤ 1 := by
          have hm := mul_pos hcgs_pos hqt0_pos
          dsimp only [cgFac_val]; linarith only [hm]
        have hm2 : remD_val * cgFac_val ≤ remD_val := by
          calc remD_val * cgFac_val ≤ remD_val * 1 :=
                mul_le_mul_of_nonneg_left hcg_le1 hremD_nn
            _ = remD_val := mul_one _
        have hid : dFac1_val * sFac1_val =
            ((4 * (1 + qr) ^ 2 * Kd_real dhS.mid (qr ^ 2) 1 * alLin_val) * cgFac_val -
              remD_val * cgFac_val) + dFac1_val * lamB_val := by
          dsimp only [dFac1_val, sFac1_val, remD_val]; ring
        rw [hid]; dsimp only [num2_val]; linarith only [hm1, hm2]
      exact hfinish_A num2_val hshPosB hdFacNnB hnum2_le
        (B.lt_sound hmu_ltB (Bmem_RatPair_toB b.mu) hmem_lb2)
    · rw [ite_eq_right hr0_posB] at hLeaf; cases hLeaf

private theorem secondMethodIntervalComparison
    (b : BandSpec)
    (hb : b.Valid)
    (r0 : B)
    (r1 : B)
    (t0a : B)
    (t0b : B)
    (dlS : B)
    (qr : ℝ)
    (qt0 : ℝ)
    (qd : ℝ)
    (hqr1 : qr < 1)
    (hqt0_pos : 0 < qt0)
    (hqd0 : 0 < qd)
    (hr0_nn : 0 ≤ r0.mid)
    (ht0a_nn : 0 ≤ t0a.mid)
    (ht0b_8 : t0b.mid ≤ 1 / 8)
    (hqr_lo : r0.mid ≤ qr)
    (hqt0_lo : t0a.mid ≤ qt0)
    (hqt0_hi : qt0 ≤ t0b.mid)
    (hqd2 : qd ≤ 1 / 2)
    (hqp01 :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      qp0 < qp1)
    (hD_nn :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      0 ≤ D_twoPt qp0 qp1 qd)
    (hsh_nn :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      0 ≤ sh_twoPt qp0 qp1)
    (hmem_r0 : Bmem r0 r0.mid)
    (hmem_t0a : Bmem t0a t0a.mid)
    (hmem_t0b : Bmem t0b t0b.mid)
    (klo_val : ℝ)
    (hmem_klo : Bmem (KOdeArb dlS) klo_val)
    (hklo_pos : 0 < klo_val)
    (hs2_le : s_real qd ^ 2 ≤ 4 * qd * (1 - qd) / klo_val)
    (ht0a_pos : 0 < t0a.mid)
    (kd : B)
    (kdPq : B)
    (dPol : B)
    (sPol : B)
    (lamPol : B)
    (shPolHi : B)
    (hshPolHi_eq : ((B.one.div (cL.mul (B.one.add r0))).sub
            (t0a.div
              (cL.mul
                ((B.one.sub t0a.sq).sqrt.add
                  (B.one.sub (r0.mul t0a).sq).sqrt)))).add
        (t0b.mul (B.one.sub ((GDerivPt t0b.sq).lowerBall.div fourL))) =
      shPolHi)
    (hshPolPosB : shPolHi.pos = true)
    (lbB : B)
    (hlbB_eq : ((((KOdeArb dlS).div B.four).mul dPol).mul (sPol.add lamPol)).div
        shPolHi.sq =
      lbB)
    (hmu_ltB : b.mu.toB.lt lbB = true)
    (hok_gpT0b : (GDerivPt t0b.sq).ok = true)
    (remUse_val : ℝ)
    (hmem_dPol :
      let dPol_val : ℝ := 4 * kd.lbOf + 4 * (t0a.mid * t0a.mid ^ 2) * kdPq.lbOf - remUse_val;
      Bmem dPol dPol_val)
    (hdPol_pos :
      let dPol_val : ℝ := 4 * kd.lbOf + 4 * (t0a.mid * t0a.mid ^ 2) * kdPq.lbOf - remUse_val;
      0 < dPol_val)
    (hD_pol_bound :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      let qz : ℝ := qp1 - qp0;
      let dPol_val : ℝ := 4 * kd.lbOf + 4 * (t0a.mid * t0a.mid ^ 2) * kdPq.lbOf - remUse_val;
      qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) * dPol_val ≤ D_twoPt qp0 qp1 qd)
    (hmem_sPol :
      let sPol_val : ℝ := b.alR * r0.mid * (gtildeVal (r1.mul t0b)).lbOf +
        (1 - b.alR) * (gtildeVal t0b).lbOf;
      Bmem sPol sPol_val)
    (hsPol_le :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      let sPol_val : ℝ := b.alR * r0.mid * (gtildeVal (r1.mul t0b)).lbOf +
        (1 - b.alR) * (gtildeVal t0b).lbOf;
      qt0 * sPol_val ≤ Spair_twoPt b.alR qp0 qp1)
    (lamPol_val : ℝ)
    (hmem_lamPol : Bmem lamPol lamPol_val)
    (hlamPol_le :
      let qp0 : ℝ := 1 - qt0 ^ 2;
      let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
      qt0 * lamPol_val ≤ b.lamR * D_twoPt qp0 qp1 qd) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    b.muR * s_real qd ^ 2 * sh_twoPt qp0 qp1 ^ 2 ≤
      D_twoPt qp0 qp1 qd *
        (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) := by
  let qp0 : ℝ := 1 - qt0 ^ 2
  let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2
  let qz : ℝ := qp1 - qp0
  let dPol_val : ℝ := 4 * kd.lbOf + 4 * (t0a.mid * t0a.mid ^ 2) * kdPq.lbOf - remUse_val
  let sPol_val : ℝ := b.alR * r0.mid * (gtildeVal (r1.mul t0b)).lbOf +
    (1 - b.alR) * (gtildeVal t0b).lbOf
  change qp0 < qp1 at hqp01
  change 0 ≤ D_twoPt qp0 qp1 qd at hD_nn
  change 0 ≤ sh_twoPt qp0 qp1 at hsh_nn
  change Bmem dPol dPol_val at hmem_dPol
  change 0 < dPol_val at hdPol_pos
  change qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) * dPol_val ≤ D_twoPt qp0 qp1 qd at hD_pol_bound
  change Bmem sPol sPol_val at hmem_sPol
  change qt0 * sPol_val ≤ Spair_twoPt b.alR qp0 qp1 at hsPol_le
  change qt0 * lamPol_val ≤ b.lamR * D_twoPt qp0 qp1 qd at hlamPol_le
  change b.muR * s_real qd ^ 2 * sh_twoPt qp0 qp1 ^ 2 ≤
    D_twoPt qp0 qp1 qd *
      (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd)
  -- `shPolHi` and `lbB`
  have hmem_gpT0b : Bmem (GDerivPt (B.sq t0b)) (G_deriv1 (t0b.mid ^ 2)) :=
    Bmem_GDerivPt (Bmem_sq hmem_t0b) (sq_nonneg _) (by nlinarith only [ht0a_nn, hqt0_lo,
      hqt0_hi, ht0b_8])
  set shPolHi_val :=
    (1 / (cL_real * (1 + r0.mid)) -
     t0a.mid / (cL_real * (Real.sqrt (1 - t0a.mid ^ 2) + Real.sqrt (1 - (r0.mid *
       t0a.mid) ^ 2)))) +
    t0b.mid * (1 - (GDerivPt (B.sq t0b)).lbOf / (4 * cL_real))
  have hmem_shPolHi : Bmem shPolHi shPolHi_val := by
    rw [← hshPolHi_eq]
    exact Bmem_add
      (Bmem_sub
        (Bmem_div Bmem_one (Bmem_mul Bmem_cL (Bmem_add Bmem_one hmem_r0)))
        (Bmem_div hmem_t0a (Bmem_mul Bmem_cL
          (Bmem_add (Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq hmem_t0a)))
            (Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq (Bmem_mul hmem_r0 hmem_t0a))))))))
      (Bmem_mul hmem_t0b
        (Bmem_sub Bmem_one (Bmem_div (Bmem_lowerBall_lbOf _) (Bmem_mul Bmem_four
          Bmem_cL))))
  have hshPolHi_pos : 0 < shPolHi_val := B.pos_sound hshPolPosB hmem_shPolHi
  have hsh_B := reg2_sh_methodB hr0_nn hqr_lo hqr1 ht0a_pos hqt0_lo hqt0_hi ht0b_8
    (lbOf_le_of_ok hmem_gpT0b hok_gpT0b)
  have hqz_pos : 0 < qz := sub_pos.mpr hqp01
  have hsh_le_B : sh_twoPt qp0 qp1 ≤ shPolHi_val * (qz / qt0) :=
    (div_le_iff₀ (div_pos hqz_pos hqt0_pos)).mp hsh_B
  have hsh2_le_B : (sh_twoPt qp0 qp1) ^ 2 ≤ shPolHi_val ^ 2 * (qz ^ 2 / qt0 ^ 2) := by
    calc (sh_twoPt qp0 qp1) ^ 2
        ≤ (shPolHi_val * (qz / qt0)) ^ 2 := pow_le_pow_left₀ hsh_nn hsh_le_B 2
      _ = shPolHi_val ^ 2 * (qz ^ 2 / qt0 ^ 2) := by ring
  set lbB_val := (((klo_val / 4) * dPol_val) * (sPol_val + lamPol_val)) / shPolHi_val ^ 2
  have hmem_lbB : Bmem lbB lbB_val := by
    rw [← hlbB_eq]
    exact Bmem_div
      (Bmem_mul (Bmem_mul (Bmem_div hmem_klo Bmem_four) hmem_dPol)
        (Bmem_add hmem_sPol hmem_lamPol))
      (Bmem_sq hmem_shPolHi)
  have hmu_lt : b.muR < lbB_val := B.lt_sound hmu_ltB (Bmem_RatPair_toB b.mu) hmem_lbB
  have hlb_pos : 0 < lbB_val := lt_trans hb.mu_pos hmu_lt
  have htot_pos : 0 < sPol_val + lamPol_val := by
    dsimp only [lbB_val] at hlb_pos
    rw [div_pos_iff_of_pos_right (pow_pos hshPolHi_pos 2)] at hlb_pos
    exact pos_of_mul_pos_right hlb_pos (mul_pos (div_pos hklo_pos (by norm_num))
      hdPol_pos).le
  have hSp_B : qt0 * (sPol_val + lamPol_val) ≤ Spair_twoPt b.alR qp0 qp1 + b.lamR *
    D_twoPt qp0 qp1 qd := by
    rw [mul_add]; exact add_le_add hsPol_le hlamPol_le
  calc b.muR * (s_real qd) ^ 2 * (sh_twoPt qp0 qp1) ^ 2
      ≤ lbB_val * (s_real qd) ^ 2 * (sh_twoPt qp0 qp1) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmu_lt.le (sq_nonneg _))
          (sq_nonneg _)
    _ ≤ lbB_val * (4 * qd * (1 - qd) / klo_val) * (shPolHi_val ^ 2 * (qz ^ 2 / qt0 ^ 2))
      := by
        have h1 : 0 ≤ 4 * qd * (1 - qd) / klo_val :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hqd0.le) (by linarith only
            [hqd2])) hklo_pos.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs2_le hlb_pos.le) hsh2_le_B
          (sq_nonneg _) (mul_nonneg hlb_pos.le h1)
    _ = (qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) * dPol_val) * (qt0 * (sPol_val + lamPol_val))
      := by
        dsimp only [lbB_val]
        have hk_ne := hklo_pos.ne'
        have hsh_ne := (pow_pos hshPolHi_pos 2).ne'
        have ht_ne := hqt0_pos.ne'
        field_simp [hk_ne, hsh_ne, ht_ne]
    _ ≤ D_twoPt qp0 qp1 qd * (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) :=
        mul_le_mul hD_pol_bound hSp_B (mul_pos hqt0_pos htot_pos).le hD_nn

private theorem secondMethodComparison (b : BandSpec) (hb : b.Valid)
    (h2 : C2Cover
      (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
        (B.one.add (B.two.mul (b.al.toB.mul (B.one.sub b.al.toB)).sqrt)))
      B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall) (p0 p1 : ℝ)
    (hp : 63 / 64 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1) (r0 r1 t0a t0b dlS dhS : B) (tag : ℕ) (qr qt0 qd : ℝ)
    (hLeaf : (have kloS := KOdeArb dlS;
      if (tag == 0 || tag == 1) = true then
        if t0b.le (B.ofRat 1 64) = true then
          have r := r0.hull r1;
          have t0 := t0a.hull t0b;
          have kd := KdRArb r dhS;
          have onePlusR := B.one.add r;
          have oneMinusR := B.one.sub r;
          have oneMinusR2 := B.one.sub r.sq;
          have lamBRaw :=
            if dlS.exactEq B.zero = true then B.zero
            else
              (((b.lam.toB.mul dlS).mul (B.one.sub dlS)).mul
                    (oneMinusR2.sq.mul kd)).sub
                ((((b.lam.toB.mul fastCT0Small.w0Hi).mul (dhS.mul t0.sq)).mul
                      (onePlusR.mul oneMinusR.sq)).div
                  B.four);
          have lamB := if lamBRaw.nonneg = true then lamBRaw else B.zero;
          have shFac :=
            B.one.sub (((fastCT0Small.cqLo.div B.two).mul t0).mul onePlusR);
          have dFac1 :=
            ((B.four.mul onePlusR.sq).mul kd).sub
              (((fastCT0Small.w0Hi.mul t0.sq).mul onePlusR).div
                (B.one.sub dhS));
          have alLin := (b.al.toB.mul r).add (B.one.sub b.al.toB);
          have cgFac := B.one.sub (fastCT0Small.cgHi.mul t0);
          if (tag == 0) = true then
            have sFac1 := (alLin.mul cgFac).add lamB;
            have lb := ((kloS.mul cL.sq).mul (dFac1.mul sFac1)).div shFac.sq;
            band shFac.pos (band dFac1.nonneg (b.mu.toB.lt lb))
          else
            if r0.pos = true then
              have qHi :=
                ((dhS.mul (B.one.sub dhS)).mul (B.one.sub r0.sq).sq).div
                  r0.sq;
              have sq1q := (B.one.add qHi).sqrt;
              have f1 := (B.one.add sq1q).div B.two;
              have f2 :=
                (B.one.add (B.one.add ((sq1q.sub B.one).div B.two)).sqrt).div
                  B.two;
              have prodLo := B.one.div (f1.mul f2);
              have remD :=
                (((fastCT0Small.w0Hi.mul t0.sq).mul onePlusR).mul alLin).div
                  (B.one.sub dhS);
              have num2 :=
                (((prodLo.mul
                              (B.one.add
                                (B.two.mul
                                  (b.al.toB.mul
                                      (B.one.sub b.al.toB)).sqrt))).mul
                          cgFac).sub
                      remD).add
                  (dFac1.mul lamB);
              have lb2 := ((kloS.mul cL.sq).mul num2).div shFac.sq;
              band shFac.pos (band dFac1.nonneg (b.mu.toB.lt lb2))
            else false
        else false
      else
        if (tag == 2) = true then
          if band t0a.pos (t0b.le tQuad) = true then
            have r := r0.hull r1;
            have kd := KdRArb r dhS;
            have p0Iv := (B.one.sub t0b.sq).hull (B.one.sub t0a.sq);
            have p1Iv :=
              (B.one.sub (r1.mul t0b).sq).hull (B.one.sub (r0.mul t0a).sq);
            have kdPq := KdAbArb p0Iv p1Iv dhS;
            have twIv := (r0.mul t0a).hull t0b;
            match psiJet twIv with
            | (pj0, pj1, pj2) =>
              have w0w :=
                (((B.three.mul pj0).add ((B.five.mul twIv).mul pj1)).add
                      (twIv.sq.mul pj2)).div
                  B.four;
              have w0wHi := w0w.upperBall;
              have rem1 :=
                ((w0wHi.mul t0b.sq).div
                    ((B.one.sub dhS).mul (B.one.add r0))).upperBall;
              have remUse :=
                if r0.pos = true then
                  rem1.min
                    (((t0b.mul t0b.sq).mul w0wHi).div
                        (B.two.mul (r0.mul t0a))).upperBall
                else rem1;
              have t0a3 := t0a.mul t0a.sq;
              have dPol :=
                ((B.four.mul kd.lowerBall).add
                      ((B.four.mul t0a3).mul kdPq.lowerBall)).sub
                  remUse;
              if dPol.pos = true then
                have gRtLo := (gtildeVal (r1.mul t0b)).lowerBall;
                have gTLo := (gtildeVal t0b).lowerBall;
                have sPol :=
                  ((b.al.toB.mul r0).mul gRtLo).add
                    ((B.one.sub b.al.toB).mul gTLo);
                have lamPol :=
                  if dlS.exactEq B.zero = true then B.zero
                  else
                    ((b.lam.toB.mul dlS).mul (B.one.sub dlS)).mul
                      ((B.one.sub r1.sq).sq.mul dPol);
                have denSqrt :=
                  (B.one.sub t0a.sq).sqrt.add
                    (B.one.sub (r0.mul t0a).sq).sqrt;
                have shPolHi :=
                  ((B.one.div (cL.mul (B.one.add r0))).sub
                        (t0a.div (cL.mul denSqrt))).add
                    (t0b.mul
                      (B.one.sub ((GDerivPt t0b.sq).lowerBall.div fourL)));
                have lbB :=
                  (((kloS.div B.four).mul dPol).mul (sPol.add lamPol)).div
                    shPolHi.sq;
                band shPolHi.pos (b.mu.toB.lt lbB)
              else false
          else false
        else false) =
      true) (hqr0 : 0 ≤ qr) (hqr1 : qr < 1) (hqt0_pos : 0 < qt0) (hqt0_8 : qt0 ≤ 1 / 8)
    (hqd0 : 0 < qd) (hr0_nn : 0 ≤ r0.mid) (hr1_le1 : r1.mid ≤ 1) (ht0a_nn : 0 ≤ t0a.mid)
    (ht0b_8 : t0b.mid ≤ 1 / 8) (hqr_lo : r0.mid ≤ qr) (hqr_hi : qr ≤ r1.mid)
    (hqt0_lo : t0a.mid ≤ qt0) (hqt0_hi : qt0 ≤ t0b.mid) (hdl_qd : dlS.mid ≤ qd)
    (hqd_dh : qd ≤ dhS.mid) (hdh_lt16 : dhS.mid < 1 / 16) (hdh_pos : 0 < dhS.mid)
    (hqd2 : qd ≤ 1 / 2) (hdh2 : dhS.mid ≤ 1 / 2) :
    let qp0 : ℝ := 1 - qt0 ^ 2;
    let qp1 : ℝ := 1 - qr ^ 2 * qt0 ^ 2;
    let _qz : ℝ := qp1 - qp0;
    ∀ (_hqr2_lt1 : qr ^ 2 < 1),
    ∀ (_hqp0_pos : 0 < qp0),
    ∀ (_hqp01 : qp0 < qp1),
    ∀ (_hqp1_le1 : qp1 ≤ 1),
    ∀ (_hD_nn : 0 ≤ D_twoPt qp0 qp1 qd),
    ∀ (_hsh_nn : 0 ≤ sh_twoPt qp0 qp1),
    ∀ (_hal_pos : 0 < b.alR),
    ∀ (_hal_lt1 : b.alR < 1),
    ∀ (_hlam_pos : 0 < b.lamR),
    ∀ (_hmem_r0 : Bmem r0 r0.mid),
    ∀ (_hmem_r1 : Bmem r1 r1.mid),
    ∀ (_hmem_t0a : Bmem t0a t0a.mid),
    ∀ (_hmem_t0b : Bmem t0b t0b.mid),
    ∀ (_hmem_dl : Bmem dlS dlS.mid),
    ∀ (_hmem_dh : Bmem dhS dhS.mid),
    ∀ (_hmem_rIv : Bmem (r0.hull r1) qr),
    ∀ (klo_val : ℝ),
    ∀ (_hmem_klo : Bmem (KOdeArb dlS) klo_val),
    ∀ (_hklo_pos : 0 < klo_val),
    ∀ (_hs2_le : s_real qd ^ 2 ≤ 4 * qd * (1 - qd) / klo_val),
    ∀ (_htag01 : ¬(tag == 0 || tag == 1) = true),
    b.muR * s_real qd ^ 2 * sh_twoPt qp0 qp1 ^ 2 ≤
      D_twoPt qp0 qp1 qd *
        (Spair_twoPt b.alR qp0 qp1 + b.lamR * D_twoPt qp0 qp1 qd) := by
  intro qp0 qp1 qz hqr2_lt1 hqp0_pos hqp01 hqp1_le1 hD_nn hsh_nn hal_pos hal_lt1 hlam_pos hmem_r0
    hmem_r1 hmem_t0a hmem_t0b hmem_dl hmem_dh hmem_rIv klo_val hmem_klo hklo_pos hs2_le htag01
  rw [ite_eq_right htag01] at hLeaf
  by_cases htag2 : (tag == 2) = true
  · rw [ite_eq_left htag2] at hLeaf
    by_cases hcond2 : band (B.pos t0a) (B.le t0b tQuad) = true
    · rw [ite_eq_left hcond2] at hLeaf
      dsimp only at hLeaf
      obtain ⟨ht0a_posB, _⟩ := band_eq_true_iff.mp hcond2
      have ht0a_pos : 0 < t0a.mid := B.pos_sound ht0a_posB hmem_t0a
      generalize hkd_eq : KdRArb (B.hull r0 r1) dhS = kd at *
      generalize hkdPq_eq : KdAbArb
        (B.hull (B.sub B.one (B.sq t0b)) (B.sub B.one (B.sq t0a)))
        (B.hull (B.sub B.one (B.sq (B.mul r1 t0b))) (B.sub B.one (B.sq (B.mul r0 t0a))))
        dhS = kdPq at *
      generalize htwIv_eq : B.hull (B.mul r0 t0a) t0b = twIv at *
      rcases hpsi : psiJet twIv with ⟨pj0, pj1, pj2⟩
      rw [hpsi] at hLeaf; dsimp only at hLeaf
      generalize hw0w_eq : B.div (B.add (B.add
        (B.mul B.three pj0)
        (B.mul (B.mul B.five twIv) pj1))
        (B.mul (B.sq twIv) pj2)) B.four = w0w at *
      generalize hrem1_eq : B.div (B.mul w0w.upperBall (B.sq t0b))
        (B.mul (B.sub B.one dhS) (B.add B.one r0)) = rem1_raw at *
      generalize hrem2_eq : B.div (B.mul (B.mul t0b (B.sq t0b)) w0w.upperBall)
        (B.mul B.two (B.mul r0 t0a)) = rem2_raw at *
      generalize hremUse_eq :
        (if B.pos r0 then B.min rem1_raw.upperBall rem2_raw.upperBall else rem1_raw.upperBall)
          = remUse at *
      generalize hdPol_eq : B.sub
        (B.add (B.mul B.four kd.lowerBall) (B.mul (B.mul B.four (B.mul t0a (B.sq t0a)))
          kdPq.lowerBall))
        remUse = dPol at *
      by_cases hdPolPosB : B.pos dPol = true
      · rw [ite_eq_left hdPolPosB] at hLeaf
        obtain ⟨hshPolPosB, hmu_ltB⟩ := band_eq_true_iff.mp hLeaf
        generalize hsPol_eq : B.add
          (B.mul (B.mul b.al.toB r0) (gtildeVal (B.mul r1 t0b)).lowerBall)
          (B.mul (B.sub B.one b.al.toB) (gtildeVal t0b).lowerBall) = sPol at *
        generalize hlamPol_eq :
          (if B.exactEq dlS B.zero then B.zero
           else B.mul (B.mul (B.mul b.lam.toB dlS) (B.sub B.one dlS))
             (B.mul (B.sq (B.sub B.one (B.sq r1))) dPol)) = lamPol at *
        generalize hshPolHi_eq : B.add
          (B.sub (B.div B.one (B.mul cL (B.add B.one r0)))
            (B.div t0a (B.mul cL (B.add (B.sqrt (B.sub B.one (B.sq t0a)))
              (B.sqrt (B.sub B.one (B.sq (B.mul r0 t0a))))))))
          (B.mul t0b (B.sub B.one (B.div (GDerivPt (B.sq t0b)).lowerBall fourL))) = shPolHi at *
        generalize hlbB_eq : B.div
          (B.mul (B.mul (B.div (KOdeArb dlS) B.four) dPol) (B.add sPol lamPol))
          (B.sq shPolHi) = lbB at *
        -- Extract `.ok = true` flags
        have hok_dPol : dPol.ok = true := B.ok_pos hdPolPosB
        have hok_add_kd : (B.add (B.mul B.four kd.lowerBall)
            (B.mul (B.mul B.four (B.mul t0a (B.sq t0a))) kdPq.lowerBall)).ok = true := by
          have h1 := hok_dPol; rw [← hdPol_eq, B.ok_sub] at h1
          exact (band_eq_true_iff.mp h1).1
        have hok_kd : kd.ok = true := by
          have h1 := hok_add_kd; rw [B.ok_add] at h1
          have h2 := (B.ok_mul (band_eq_true_iff.mp h1).1).2
          rwa [B.ok_lowerBall] at h2
        have hok_kdPq : kdPq.ok = true := by
          have h1 := hok_add_kd; rw [B.ok_add] at h1
          have h2 := (B.ok_mul (band_eq_true_iff.mp h1).2).2
          rwa [B.ok_lowerBall] at h2
        have hok_remUse : remUse.ok = true := by
          have h1 := hok_dPol; rw [← hdPol_eq, B.ok_sub] at h1
          exact (band_eq_true_iff.mp h1).2
        have hok_rem1 : rem1_raw.ok = true := by
          have h1 := hok_remUse; rw [← hremUse_eq] at h1
          by_cases hr0p : B.pos r0 = true
          · rw [ite_eq_left hr0p, B.ok_min] at h1
            have h2 := (band_eq_true_iff.mp h1).1; rwa [B.ok_upperBall] at h2
          · rw [ite_eq_right hr0p, B.ok_upperBall] at h1; exact h1
        have hok_w0w : w0w.ok = true := by
          have h1 := hok_rem1; rw [← hrem1_eq] at h1
          have h2 := (B.ok_mul (B.ok_div h1).1).1
          rwa [B.ok_upperBall] at h2
        have hok_sPol : sPol.ok = true := by
          have h1 := (B.ok_lt hmu_ltB).2; rw [← hlbB_eq] at h1
          have h2 := (B.ok_mul (B.ok_div h1).1).2
          rw [B.ok_add] at h2; exact (band_eq_true_iff.mp h2).1
        have hok_gRt : (gtildeVal (B.mul r1 t0b)).ok = true := by
          have ha := hok_sPol; rw [← hsPol_eq, B.ok_add] at ha
          have h2 := (B.ok_mul (band_eq_true_iff.mp ha).1).2
          rwa [B.ok_lowerBall] at h2
        have hok_gT : (gtildeVal t0b).ok = true := by
          have ha := hok_sPol; rw [← hsPol_eq, B.ok_add] at ha
          have h2 := (B.ok_mul (band_eq_true_iff.mp ha).2).2
          rwa [B.ok_lowerBall] at h2
        have hok_gpT0b : (GDerivPt (B.sq t0b)).ok = true := by
          have ha := B.ok_pos hshPolPosB; rw [← hshPolHi_eq, B.ok_add] at ha
          have h1 := (B.ok_mul (band_eq_true_iff.mp ha).2).2
          rw [B.ok_sub] at h1
          have h2 := (B.ok_div (band_eq_true_iff.mp h1).2).1
          rwa [B.ok_lowerBall] at h2
        -- Local `w0_kern` enclosure via `psiJet`
        have hmem_w0w_at : ∀ t : ℝ, r0.mid * t0a.mid ≤ t → t ≤ t0b.mid → Bmem w0w (w0_kern t)
          := by
          intro t ht_lo ht_hi
          have ht0 : 0 ≤ t := (mul_nonneg hr0_nn ht0a_pos.le).trans ht_lo
          have ht34 : t ≤ 3 / 4 := (ht_hi.trans ht0b_8).trans (by norm_num)
          have hmem_tw : Bmem twIv t := by
            rw [← htwIv_eq]
            exact Bmem_hull (Bmem_mul hmem_r0 hmem_t0a) hmem_t0b
              ⟨le_trans (min_le_left _ _) ht_lo, le_trans ht_hi (le_max_right _ _)⟩
          have hpsij := psiJet_sound hmem_tw ht0 ht34
          rw [hpsi] at hpsij
          obtain ⟨hpj0, hpj1, hpj2⟩ := hpsij
          rw [← hw0w_eq]; unfold w0_kern
          exact Bmem_div
            (Bmem_add (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul (Bmem_mul Bmem_five
              hmem_tw) hpj1))
              (Bmem_mul (Bmem_sq hmem_tw) hpj2))
            Bmem_four
        have hw0w_nn : 0 ≤ w0w.ubOf := by
          have hr0t0a_le_t0b : r0.mid * t0a.mid ≤ t0b.mid := by
            calc r0.mid * t0a.mid ≤ qr * qt0 := mul_le_mul hqr_lo hqt0_lo ht0a_pos.le hqr0
              _ ≤ 1 * t0b.mid := mul_le_mul hqr1.le hqt0_hi hqt0_pos.le zero_le_one
              _ = t0b.mid := one_mul _
          have hw0_pos_t0b := (w0_pos_and_rem_pos (ht0a_pos.le.trans (hqt0_lo.trans hqt0_hi))
            (ht0b_8.trans (by norm_num))).1
          exact hw0_pos_t0b.le.trans
            (le_ubOf_of_ok (hmem_w0w_at t0b.mid hr0t0a_le_t0b le_rfl) hok_w0w)
        have hw0w_bd : ∀ t ∈ Set.Ioo (qr * qt0) qt0, w0_kern t ≤ w0w.ubOf := by
          intro t ht
          have ht_lo : r0.mid * t0a.mid ≤ t :=
            (mul_le_mul hqr_lo hqt0_lo ht0a_pos.le hqr0).trans ht.1.le
          have ht_hi : t ≤ t0b.mid := ht.2.le.trans hqt0_hi
          exact le_ubOf_of_ok (hmem_w0w_at t ht_lo ht_hi) hok_w0w
        -- `kd`, `kdPq`, `remUse`, and `dPol`
        have hmem_kd : Bmem kd (Kd_real dhS.mid (qr ^ 2) 1) := by
          rw [← hkd_eq]; exact Bmem_KdRArb hmem_rIv hmem_dh hqr0 hqr1.le hdh_pos.le hdh2
        have hmem_kdPq : Bmem kdPq (Kd_real dhS.mid qp0 qp1) := by
          exact differenceEvaluatorEnclosure p0 p1 hp r0 r1 t0a t0b dhS qr qt0 hqr0 hqt0_pos
            hr0_nn hqr_lo hqr_hi hqt0_lo hqt0_hi hdh_pos hdh2 hqp0_pos hqp01 hqp1_le1 hmem_r0
            hmem_r1 hmem_t0a hmem_t0b hmem_dh ht0a_pos kdPq hkdPq_eq
        have hmem_rem1 : Bmem rem1_raw ((w0w.ubOf * t0b.mid ^ 2) / ((1 - dhS.mid) * (1 +
          r0.mid))) := by
          rw [← hrem1_eq]
          exact Bmem_div (Bmem_mul (Bmem_upperBall_ubOf _) (Bmem_sq hmem_t0b))
            (Bmem_mul (Bmem_sub Bmem_one hmem_dh) (Bmem_add Bmem_one hmem_r0))
        have hrem1_ub : w0w.ubOf * t0b.mid ^ 2 / ((1 - dhS.mid) * (1 + r0.mid)) ≤ rem1_raw.ubOf
          :=
          le_ubOf_of_ok hmem_rem1 hok_rem1
        have hremUse_ex : ∃ remUse_val : ℝ, Bmem remUse remUse_val ∧
            dPol.ok = true ∧
            qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) *
              (4 * kd.lbOf + 4 * t0a.mid ^ 3 * kdPq.lbOf - remUse_val) ≤
              D_twoPt qp0 qp1 qd := by
          exact secondMethodRemainderEnclosure b h2 r0 t0a t0b dhS qr qt0 qd hqr1 hqt0_pos hqd0
            hr0_nn ht0b_8 hqr_lo hqt0_lo hqt0_hi hqd_dh hdh_lt16 hqd2 hmem_r0 hmem_t0a hmem_t0b
            ht0a_pos kd kdPq w0w rem1_raw rem2_raw hrem2_eq remUse hremUse_eq dPol hok_dPol
            hok_kd hok_kdPq hok_remUse hw0w_nn hw0w_bd hmem_kd hmem_kdPq hrem1_ub
        obtain ⟨remUse_val, hmem_remUse, _, hD_lo_B⟩ := hremUse_ex
        set dPol_val := (4 * kd.lbOf + (4 * (t0a.mid * t0a.mid ^ 2)) * kdPq.lbOf) - remUse_val
        have hmem_dPol : Bmem dPol dPol_val := by
          rw [← hdPol_eq]
          exact Bmem_sub
            (Bmem_add (Bmem_mul Bmem_four (Bmem_lowerBall_lbOf _))
              (Bmem_mul (Bmem_mul Bmem_four (Bmem_mul hmem_t0a (Bmem_sq hmem_t0a)))
                (Bmem_lowerBall_lbOf _)))
            hmem_remUse
        have hdPol_pos : 0 < dPol_val := B.pos_sound hdPolPosB hmem_dPol
        have hD_pol_bound : qd * (1 - qd) * (qz ^ 2 / qt0 ^ 3) * dPol_val ≤ D_twoPt qp0 qp1 qd
          := by
          convert hD_lo_B using 2; dsimp only [dPol_val]; ring
        -- `sPol` and `lamPol`
        set sPol_val := (b.alR * r0.mid) * (gtildeVal (B.mul r1 t0b)).lbOf +
          (1 - b.alR) * (gtildeVal t0b).lbOf
        have hmem_sPol : Bmem sPol sPol_val := by
          rw [← hsPol_eq]
          exact Bmem_add
            (Bmem_mul (Bmem_mul (Bmem_RatPair_toB b.al) hmem_r0) (Bmem_lowerBall_lbOf _))
            (Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al)) (Bmem_lowerBall_lbOf _))
        have hsPol_le : qt0 * sPol_val ≤ Spair_twoPt b.alR qp0 qp1 := by
          exact secondMethodPairLowerBound b r0 r1 t0a t0b qr qt0 hqr0 hqt0_pos hqt0_8 hr0_nn
            hr1_le1 ht0a_nn ht0b_8 hqr_lo hqr_hi hqt0_lo hqt0_hi hal_pos hal_lt1 hmem_r1
            hmem_t0b hok_gRt hok_gT
        have hlamPol_ex : ∃ lamPol_val : ℝ, Bmem lamPol lamPol_val ∧
            qt0 * lamPol_val ≤ b.lamR * D_twoPt qp0 qp1 qd := by
          exact secondMethodLambdaEnclosure b h2 p0 p1 hp r1 t0a dlS qr qt0 qd hqr0 hqt0_pos
            hqd0 hr1_le1 hqr_hi hdl_qd hqd2 hqr2_lt1 hD_nn hlam_pos hmem_r1 hmem_dl kd kdPq
            dPol lamPol hlamPol_eq remUse_val hmem_dPol hdPol_pos hD_pol_bound
        obtain ⟨lamPol_val, hmem_lamPol, hlamPol_le⟩ := hlamPol_ex
        exact secondMethodIntervalComparison b hb r0 r1 t0a t0b dlS qr qt0 qd hqr1 hqt0_pos
          hqd0 hr0_nn ht0a_nn ht0b_8 hqr_lo hqt0_lo hqt0_hi hqd2 hqp01 hD_nn hsh_nn hmem_r0
          hmem_t0a hmem_t0b klo_val hmem_klo hklo_pos hs2_le ht0a_pos kd kdPq dPol sPol lamPol
          shPolHi hshPolHi_eq hshPolPosB lbB hlbB_eq hmu_ltB hok_gpT0b remUse_val hmem_dPol
          hdPol_pos hD_pol_bound hmem_sPol hsPol_le lamPol_val hmem_lamPol hlamPol_le
      · rw [ite_eq_right hdPolPosB] at hLeaf; cases hLeaf
    · rw [ite_eq_right hcond2] at hLeaf; cases hLeaf
  · rw [ite_eq_right htag2] at hLeaf; cases hLeaf

theorem reg2_sound_aux {b : BandSpec} (hb : b.Valid)
    (h2 : C2Cover
      (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
        (B.add B.one (B.mul B.two (B.sqrt (B.mul b.al.toB (B.sub B.one b.al.toB))))))
      B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 63 / 64 ≤ p0 ∧ p0 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d := by
  rcases hp.2.1.eq_or_lt with rfl | hp01
  · unfold TwoPtIneqAux D_twoPt sh_twoPt; simp
  · -- Polar reparametrization `p0 = 1 - t0_pt^2`, `p1 = 1 - r_pt^2 * t0_pt^2`
    have h1mp0_pos : 0 < 1 - p0 := by linarith [hp.2.2]
    have h1mp1_nn : 0 ≤ 1 - p1 := by linarith [hp.2.2]
    set t0_pt := Real.sqrt (1 - p0)
    set r_pt := Real.sqrt ((1 - p1) / (1 - p0))
    have ht0_pt_pos : 0 < t0_pt := Real.sqrt_pos.mpr h1mp0_pos
    have ht0_pt_le : t0_pt ≤ 1 / 8 := by
      have : Real.sqrt (1 - p0) ≤ Real.sqrt ((1 / 8 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [hp.1])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hr_pt_nn : 0 ≤ r_pt := Real.sqrt_nonneg _
    have hr_pt_lt1 : r_pt < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (div_nonneg h1mp1_nn h1mp0_pos.le)
        ((div_lt_one h1mp0_pos).mpr (by linarith))
    have hp0_polar : p0 = 1 - t0_pt ^ 2 := by
      dsimp [t0_pt]; rw [Real.sq_sqrt h1mp0_pos.le]; ring
    have hp1_polar : p1 = 1 - r_pt ^ 2 * t0_pt ^ 2 := by
      dsimp [r_pt, t0_pt]
      rw [Real.sq_sqrt (div_nonneg h1mp1_nn h1mp0_pos.le), Real.sq_sqrt h1mp0_pos.le,
          div_mul_cancel₀ _ h1mp0_pos.ne']
      ring
    rw [hp0_polar, hp1_polar]
    have hdE := BandSpec_dEndpoints hb
    refine C2Cover_sound_exact
      (P := fun qr qt0 qd => 0 ≤ qr → qr < 1 → 0 < qt0 → qt0 ≤ 1 / 8 → 0 < qd → qd ≤ b.dHiR →
        TwoPtIneqAux b.alR b.muR b.lamR (1 - qt0 ^ 2) (1 - qr ^ 2 * qt0 ^ 2) qd)
      h2 ⟨BExact_zero, BExact_one, BExact_zero, BExact_tQuad, hdE.1, hdE.2.1⟩
      ?_ r_pt t0_pt d
      ⟨by rw [mid_zero]; exact hr_pt_nn, by rw [mid_one]; exact hr_pt_lt1.le⟩
      ⟨by rw [mid_zero]; exact ht0_pt_pos.le, by rw [mid_tQuad]; exact ht0_pt_le⟩
      ⟨hdE.2.2.1.trans hd.2.1, hd.2.2.trans hdE.2.2.2.1⟩
      hr_pt_nn hr_pt_lt1 ht0_pt_pos ht0_pt_le hd.1 hd.2.2
    intro r0 r1 t0a t0b dlS dhS tag qr qt0 qd hLeaf hSub hqr0 hqr1 hqt0_pos hqt0_8 hqd0 _hqdHi
    have hr0_nn : 0 ≤ r0.mid := by have := hSub.b0_lo; rwa [mid_zero] at this
    have hr1_le1 : r1.mid ≤ 1 := by have := hSub.b0_hi; rwa [mid_one] at this
    have ht0a_nn : 0 ≤ t0a.mid := by have := hSub.b1_lo; rwa [mid_zero] at this
    have ht0b_8 : t0b.mid ≤ 1 / 8 := by have := hSub.b1_hi; rwa [mid_tQuad] at this
    have hqr_lo : r0.mid ≤ qr := hSub.u0_lo
    have hqr_hi : qr ≤ r1.mid := hSub.u0_hi
    have hqt0_lo : t0a.mid ≤ qt0 := hSub.u1_lo
    have hqt0_hi : qt0 ≤ t0b.mid := hSub.u1_hi
    have hdl_qd : dlS.mid ≤ qd := hSub.u2_lo
    have hqd_dh : qd ≤ dhS.mid := hSub.u2_hi
    have hdh_lt16 : dhS.mid < 1 / 16 := lt_of_le_of_lt hSub.b2_hi hdE.2.2.2.2.1
    have hdh_pos : 0 < dhS.mid := lt_of_lt_of_le hqd0 hqd_dh
    have hqd16 : qd ≤ 1 / 16 := hqd_dh.trans hdh_lt16.le
    have hqd2 : qd ≤ 1 / 2 := hqd16.trans (by norm_num)
    have hdh2 : dhS.mid ≤ 1 / 2 := hdh_lt16.le.trans (by norm_num)
    set qp0 := 1 - qt0 ^ 2
    set qp1 := 1 - qr ^ 2 * qt0 ^ 2
    set qz := qp1 - qp0
    have hqr2_lt1 : qr ^ 2 < 1 := by nlinarith only [hqr0, hqr1]
    have hqt02_pos : 0 < qt0 ^ 2 := sq_pos_of_pos hqt0_pos
    have hqp0_pos : 0 < qp0 := by dsimp only [qp0]; nlinarith only [hqt0_pos, hqt0_8]
    have hqp01 : qp0 < qp1 := by dsimp only [qp0, qp1]; nlinarith only [hqr2_lt1, hqt02_pos]
    have hqp1_le1 : qp1 ≤ 1 := by
      have hsq := sq_nonneg (qr * qt0)
      dsimp only [qp1]; nlinarith only [hsq]
    have hD_nn : 0 ≤ D_twoPt qp0 qp1 qd :=
      D_twoPt_nonneg hqp0_pos.le hqp01.le hqp1_le1 hqd0.le (hqd2.trans (by norm_num))
    have hsh_nn : 0 ≤ sh_twoPt qp0 qp1 := sh_twoPt_nonneg hqp0_pos.le hqp01.le hqp1_le1
    have hs_pos : 0 < s_real qd := s_real_pos hqd0 hqd2
    have hal_pos : 0 < b.alR := by have h := hb.al_gt_half; linarith only [h]
    have hal_lt1 : b.alR < 1 := hb.al_lt_one
    have hlam_pos : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
    have hmem_r0 := hSub.ex_x0.bmem_mid
    have hmem_r1 := hSub.ex_y0.bmem_mid
    have hmem_t0a := hSub.ex_x1.bmem_mid
    have hmem_t0b := hSub.ex_y1.bmem_mid
    have hmem_dl := hSub.ex_x2.bmem_mid
    have hmem_dh := hSub.ex_y2.bmem_mid
    have hmem_rIv : Bmem (B.hull r0 r1) qr :=
      Bmem_hull hmem_r0 hmem_r1 ⟨le_trans (min_le_left _ _) hqr_lo, le_trans hqr_hi (le_max_right _
        _)⟩
    have hmem_t0Iv : Bmem (B.hull t0a t0b) qt0 :=
      Bmem_hull hmem_t0a hmem_t0b ⟨le_trans (min_le_left _ _) hqt0_lo, le_trans hqt0_hi
        (le_max_right _ _)⟩
    obtain ⟨klo_val, hmem_klo, hklo_ge, hklo_le⟩ :=
      KOdeArb_subbox_bound hb hSub.ex_x2 hSub.b2_lo hdl_qd hqd0 hqd16
    have hklo_pos : 0 < klo_val := by linarith only [hklo_ge]
    have hs2_le : (s_real qd) ^ 2 ≤ 4 * qd * (1 - qd) / klo_val := by
      rw [KOde_real_eq hqd0 hqd2, le_div_iff₀ (pow_pos hs_pos 2)] at hklo_le
      rwa [le_div_iff₀ hklo_pos, mul_comm]
    refine ⟨hD_nn, ?_⟩
    unfold checkReg2Leaf at hLeaf
    by_cases htag01 : (tag == 0 || tag == 1) = true
    · -- Method A (`tag = 0` or `tag = 1`, `t0b ≤ 1/64`)
      rw [ite_eq_left htag01] at hLeaf
      by_cases ht0b64B : B.le t0b (B.ofRat 1 64) = true
      · rw [ite_eq_left ht0b64B] at hLeaf
        dsimp only at hLeaf
        have ht0b_64 : t0b.mid ≤ 1 / 64 :=
          B.le_sound ht0b64B hmem_t0b (by simpa using Bmem_ofRat 1 64)
        have hqt0_64 : qt0 ≤ 1 / 64 := hqt0_hi.trans ht0b_64
        have hmem_w0s : Bmem fastCT0Small.w0Hi fastCT0Small.w0Hi.ubOf := Bmem_ubOf _
        have hmem_cgs : Bmem fastCT0Small.cgHi fastCT0Small.cgHi.ubOf := Bmem_ubOf _
        have hmem_cqs : Bmem fastCT0Small.cqLo fastCT0Small.cqLo.lbOf := Bmem_lbOf _
        obtain ⟨hw0s_pos, hcgs_pos, hcqs_pos, hcg_lt1, hw0s_bd, hcgs_bd, hcqs_bd⟩ :=
          fastCT0Small_props
        generalize hw0s_eq : fastCT0Small.w0Hi.ubOf = w0s_ub at hmem_w0s hw0s_pos hw0s_bd
        generalize hcgs_eq : fastCT0Small.cgHi.ubOf = cgs_ub at hmem_cgs hcgs_pos hcg_lt1 hcgs_bd
        generalize hcqs_eq : fastCT0Small.cqLo.lbOf = cqs_lb at hmem_cqs hcqs_pos hcqs_bd
        have hmem_kd : Bmem (KdRArb (B.hull r0 r1) dhS) (Kd_real dhS.mid (qr ^ 2) 1) :=
          Bmem_KdRArb hmem_rIv hmem_dh hqr0 hqr1.le hdh_pos.le hdh2
        obtain ⟨hD_A1, hD_A2⟩ :=
          reg2_D_methodA hqr0 hqr1 hqt0_pos hqt0_64 hqd0 hqd_dh hdh_lt16 hw0s_pos hw0s_bd
        exact firstMethodIntervalComparison b hb r0 r1 t0a t0b dlS dhS tag qr qt0 qd hLeaf hqr0
          hqr1 hqt0_pos hqd0 hqr_lo hdl_qd hdh_lt16 hdh_pos hqd2 hdh2 hqr2_lt1 hD_nn hsh_nn hal_pos
          hal_lt1 hlam_pos hmem_r0 hmem_dl hmem_dh hmem_rIv hmem_t0Iv klo_val hmem_klo hklo_pos
          hs2_le hqt0_64 w0s_ub hmem_w0s hw0s_pos cgs_ub hmem_cgs hcgs_pos hcg_lt1 hcgs_bd cqs_lb
          hmem_cqs hcqs_bd hmem_kd hD_A1 hD_A2
      · rw [ite_eq_right ht0b64B] at hLeaf; cases hLeaf
    · -- Method B (`tag = 2`, `t0a > 0`, `t0b ≤ 1/8`)
      exact secondMethodComparison b hb h2 p0 p1 hp r0 r1 t0a t0b dlS dhS tag qr qt0 qd hLeaf hqr0
        hqr1 hqt0_pos hqt0_8 hqd0 hr0_nn hr1_le1 ht0a_nn ht0b_8 hqr_lo hqr_hi hqt0_lo hqt0_hi
        hdl_qd hqd_dh hdh_lt16 hdh_pos hqd2 hdh2 hqr2_lt1 hqp0_pos hqp01 hqp1_le1 hD_nn hsh_nn
        hal_pos hal_lt1 hlam_pos hmem_r0 hmem_r1 hmem_t0a hmem_t0b hmem_dl hmem_dh hmem_rIv klo_val
        hmem_klo hklo_pos hs2_le htag01

end YuHalf.Check2
