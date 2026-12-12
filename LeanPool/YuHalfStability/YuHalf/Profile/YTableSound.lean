/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Cert.YTableValid
public import LeanPool.YuHalfStability.YuHalf.Profile.IsoProfile

/-!
# `YuHalf.Profile.YTableSound`: Soundness of Pre-Verified Degree-3 ODE Table `YTable`

Proves soundness of `YValDerivTab`, `YValLeftTab`, `SValDerivPtTab`, and `SD2EnclTab`
against the real isoperimetric profile `S_iso`, `S_iso_deriv`, and `S_iso_deriv2`.
-/

@[expose] public section

namespace YuHalf.Profile

open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

noncomputable section

/-! ## 1. Third Derivative `Y_ext_d3` & Monotonicity on `[3/1024, 1/2]` -/

noncomputable def Y_ext_d2 (c : ℝ) : ℝ :=
  -(2 * Real.pi) / Y_ext c

noncomputable def Y_ext_d3 (c : ℝ) : ℝ :=
  (2 * Real.pi * Y_ext_deriv c) / (Y_ext c) ^ 2

theorem Y_ext_d2_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt Y_ext_d2 (Y_ext_d3 c) c := by
  unfold Y_ext_d2 Y_ext_d3
  have hY : Y_ext c ≠ 0 := by unfold Y_ext; positivity
  exact ((hasDerivAt_const c (-(2 * Real.pi))).div (Y_ext_hasDerivAt hc0 hc1) hY).congr_deriv (by
    ring)

theorem Y_ext_d3_antitoneOn : AntitoneOn Y_ext_d3 (Set.Icc (3 / 1024) (1 / 2)) := by
  intro c1 hc1 c2 hc2 hle
  unfold Y_ext_d3
  have he2_nn : 0 ≤ e_ext c2 := e_ext_nonneg hc2.1 hc2.2
  have he_le : e_ext c2 ≤ e_ext c1 :=
    e_ext_strictAntiOn.antitoneOn ⟨hc1.1, by linarith [hc1.2]⟩ ⟨hc2.1, by linarith [hc2.2]⟩ hle
  have hYp2_nn : 0 ≤ Y_ext_deriv c2 := by unfold Y_ext_deriv; positivity
  have hYp_le : Y_ext_deriv c2 ≤ Y_ext_deriv c1 := by
    unfold Y_ext_deriv
    exact mul_le_mul_of_nonneg_left he_le (by positivity)
  have hnum2_nn : 0 ≤ 2 * Real.pi * Y_ext_deriv c2 := by positivity
  have hnum_le : 2 * Real.pi * Y_ext_deriv c2 ≤ 2 * Real.pi * Y_ext_deriv c1 :=
    mul_le_mul_of_nonneg_left hYp_le (by positivity)
  have hY1_pos : 0 < Y_ext c1 := by unfold Y_ext; positivity
  have hY_le : Y_ext c1 ≤ Y_ext c2 := Y_ext_strictMonoOn_left.monotoneOn hc1 hc2 hle
  have hsq1_pos : 0 < (Y_ext c1) ^ 2 := sq_pos_of_pos hY1_pos
  have hsq_le : (Y_ext c1) ^ 2 ≤ (Y_ext c2) ^ 2 := by nlinarith [hY1_pos, hY_le]
  calc (2 * Real.pi * Y_ext_deriv c2) / (Y_ext c2) ^ 2
      ≤ (2 * Real.pi * Y_ext_deriv c2) / (Y_ext c1) ^ 2 :=
        div_le_div_of_nonneg_left hnum2_nn hsq1_pos hsq_le
    _ ≤ (2 * Real.pi * Y_ext_deriv c1) / (Y_ext c1) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le hsq1_pos.le

/-! ## 2. Elementary Quadratic & Cubic Taylor Remainder Bounds Around `pM ∈ [pLo, pHi]` -/

private theorem quadratic_lower_at {f f' f'' : ℝ → ℝ} {pLo pHi pM L2 : ℝ}
    (hpM : pM ∈ Set.Icc pLo pHi)
    (h1 : ∀ t ∈ Set.Icc pLo pHi, HasDerivAt f (f' t) t)
    (h2 : ∀ t ∈ Set.Icc pLo pHi, HasDerivAt f' (f'' t) t ∧ L2 ≤ f'' t) :
    ∀ x ∈ Set.Icc pLo pHi, f pM + f' pM * (x - pM) + (L2 / 2) * (x - pM) ^ 2 ≤ f x := by
  intro x hx
  have hf_cont : ContinuousOn f (Set.Icc pLo pHi) :=
    fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Set.Icc pLo pHi) :=
    fun t ht => (h2 t ht).1.continuousAt.continuousWithinAt
  let g' : ℝ → ℝ := fun t => f' t - (f' pM + L2 * (t - pM))
  have hg'_cont : ContinuousOn g' (Set.Icc pLo pHi) :=
    hf'_cont.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub
      continuousOn_const)))
  have hg'_mono : MonotoneOn g' (Set.Icc pLo pHi) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset ∅ hg'_cont ?_
    intro t ht _
    have htIcc : t ∈ Set.Icc pLo pHi := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hd, hL⟩ := h2 t htIcc
    refine ⟨f'' t - L2, ?_, sub_nonneg.mpr hL⟩
    have hp : HasDerivAt (fun y => f' pM + L2 * (y - pM)) L2 t :=
      ((hasDerivAt_const t (f' pM)).add (((hasDerivAt_id t).sub_const pM).const_mul
        L2)).congr_deriv (by ring)
    exact hd.sub hp
  have hg'_pM : g' pM = 0 := by dsimp [g']; ring
  let g : ℝ → ℝ := fun t => f t - (f pM + f' pM * (t - pM) + (L2 / 2) * (t - pM) ^ 2)
  have hg_pM : g pM = 0 := by dsimp [g]; ring
  have hg_cont : ContinuousOn g (Set.Icc pLo pHi) :=
    hf_cont.sub
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub
        continuousOn_const))).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hg_deriv : ∀ t ∈ Set.Icc pLo pHi, HasDerivAt g (g' t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun y => y - pM) 1 t := (hasDerivAt_id t).sub_const pM
    have hd2 : HasDerivAt (fun y => f pM + f' pM * (y - pM) + (L2 / 2) * (y - pM) ^ 2)
        (f' pM + L2 * (t - pM)) t :=
      (((hasDerivAt_const t (f pM)).add (hd1.const_mul (f' pM))).add
        ((hd1.pow 2).const_mul (L2 / 2))).congr_deriv (by ring)
    exact (h1 t ht).sub hd2
  suffices h0 : 0 ≤ g x by dsimp [g] at h0; linarith
  rcases le_total pM x with hle | hle
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.mono (Set.Icc_subset_Icc hpM.1 hx.2))
      (fun t ht _ => by
        have htIcc : t ∈ Set.Icc pLo pHi := ⟨hpM.1.trans ht.1.le, ht.2.le.trans hx.2⟩
        refine ⟨g' t, hg_deriv t htIcc, ?_⟩
        rw [← hg'_pM]
        exact hg'_mono hpM htIcc ht.1.le)
    linarith
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.neg.mono (Set.Icc_subset_Icc hx.1 hpM.2))
      (fun t ht _ => by
        have htIcc : t ∈ Set.Icc pLo pHi := ⟨hx.1.trans ht.1.le, ht.2.le.trans hpM.2⟩
        refine ⟨-g' t, (hg_deriv t htIcc).neg, ?_⟩
        have hle' := hg'_mono htIcc hpM ht.2.le
        linarith)
    simp only [Pi.neg_apply] at h
    linarith

private theorem Y_ext_taylor_enclosure {pLo pHi pM x : ℝ}
    (hlo : 3 / 1024 < pLo) (hhi : pHi ≤ 1 / 2)
    (hpM : pM ∈ Set.Icc pLo pHi) (hx : x ∈ Set.Icc pLo pHi) :
    let d := x - pM
    let L3 := Y_ext_d3 pHi
    let U3 := Y_ext_d3 pLo
    (∃ z3 ∈ Set.Icc (L3 / 6) (U3 / 6),
      Y_ext x = Y_ext pM + d * (Y_ext_deriv pM + d * (Y_ext_d2 pM / 2 + d * z3))) ∧
    (∃ z2 ∈ Set.Icc (L3 / 2) (U3 / 2),
      Y_ext_deriv x = Y_ext_deriv pM + d * (Y_ext_d2 pM + d * z2)) := by
  intro d L3 U3
  have hd_bounds : ∀ t ∈ Set.Icc pLo pHi, 3 / 1024 < t ∧ t < 1021 / 1024 :=
    fun t ht => ⟨lt_of_lt_of_le hlo ht.1, by linarith [ht.2, hhi]⟩
  have hd3_range : ∀ t ∈ Set.Icc pLo pHi, L3 ≤ Y_ext_d3 t ∧ Y_ext_d3 t ≤ U3 := by
    intro t ht
    have hpLo_mem : pLo ∈ Set.Icc (3 / 1024) (1 / 2) := ⟨hlo.le, (hpM.1.trans hpM.2).trans hhi⟩
    have hpHi_mem : pHi ∈ Set.Icc (3 / 1024) (1 / 2) := ⟨hlo.le.trans (hpM.1.trans hpM.2), hhi⟩
    have ht_mem : t ∈ Set.Icc (3 / 1024) (1 / 2) := ⟨hlo.le.trans ht.1, ht.2.trans hhi⟩
    exact ⟨Y_ext_d3_antitoneOn ht_mem hpHi_mem ht.2, Y_ext_d3_antitoneOn hpLo_mem ht_mem ht.1⟩
  have hL3_le_U3 : L3 ≤ U3 := (hd3_range pLo ⟨le_rfl, hpM.1.trans hpM.2⟩).1
  have hYp_lo : ∀ t ∈ Set.Icc pLo pHi,
      Y_ext_deriv pM + Y_ext_d2 pM * (t - pM) + (L3 / 2) * (t - pM) ^ 2 ≤ Y_ext_deriv t :=
    quadratic_lower_at hpM
      (fun t ht => Y_ext_deriv_hasDerivAt (hd_bounds t ht).1 (hd_bounds t ht).2)
      (fun t ht => ⟨Y_ext_d2_hasDerivAt (hd_bounds t ht).1 (hd_bounds t ht).2, (hd3_range t ht).1⟩)
  have hYp_hi : ∀ t ∈ Set.Icc pLo pHi,
      Y_ext_deriv t ≤ Y_ext_deriv pM + Y_ext_d2 pM * (t - pM) + (U3 / 2) * (t - pM) ^ 2 := by
    intro t ht
    have hneg := quadratic_lower_at (f := fun y => -Y_ext_deriv y) (f' := fun y => -Y_ext_d2 y)
      (f'' := fun y => -Y_ext_d3 y) (L2 := -U3) hpM
      (fun y hy => (Y_ext_deriv_hasDerivAt (hd_bounds y hy).1 (hd_bounds y hy).2).neg)
      (fun y hy => ⟨(Y_ext_d2_hasDerivAt (hd_bounds y hy).1 (hd_bounds y hy).2).neg,
        neg_le_neg (hd3_range y hy).2⟩) t ht
    linarith
  have hz2 : ∃ z2 ∈ Set.Icc (L3 / 2) (U3 / 2),
      Y_ext_deriv x = Y_ext_deriv pM + d * (Y_ext_d2 pM + d * z2) := by
    by_cases hd0 : d = 0
    · refine ⟨L3 / 2, ⟨le_rfl, by linarith⟩, ?_⟩
      have hx_eq : x = pM := by dsimp [d] at hd0; linarith
      rw [hx_eq, hd0]; ring
    · have hd2_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
      let r2 := Y_ext_deriv x - (Y_ext_deriv pM + Y_ext_d2 pM * d)
      have hr2_lo : (L3 / 2) * d ^ 2 ≤ r2 := by dsimp [r2, d]; linarith [hYp_lo x hx]
      have hr2_hi : r2 ≤ (U3 / 2) * d ^ 2 := by dsimp [r2, d]; linarith [hYp_hi x hx]
      refine ⟨r2 / d ^ 2, ⟨(le_div_iff₀ hd2_pos).mpr hr2_lo, (div_le_iff₀ hd2_pos).mpr hr2_hi⟩, ?_⟩
      have hd2_ne : d ^ 2 ≠ 0 := hd2_pos.ne'
      dsimp [r2]
      field_simp [hd2_ne]
      ring
  have hz3 : ∃ z3 ∈ Set.Icc (L3 / 6) (U3 / 6),
      Y_ext x = Y_ext pM + d * (Y_ext_deriv pM + d * (Y_ext_d2 pM / 2 + d * z3)) := by
    let pL : ℝ → ℝ := fun t =>
      Y_ext pM + Y_ext_deriv pM * (t - pM) + (Y_ext_d2 pM / 2) * (t - pM) ^ 2 + (L3 / 6) * (t - pM)
        ^ 3
    let pU : ℝ → ℝ := fun t =>
      Y_ext pM + Y_ext_deriv pM * (t - pM) + (Y_ext_d2 pM / 2) * (t - pM) ^ 2 + (U3 / 6) * (t - pM)
        ^ 3
    have hp_deriv : ∀ C t : ℝ, HasDerivAt
        (fun y => Y_ext pM + Y_ext_deriv pM * (y - pM) + (Y_ext_d2 pM / 2) * (y - pM) ^ 2 + (C / 6)
          * (y - pM) ^ 3)
        (Y_ext_deriv pM + Y_ext_d2 pM * (t - pM) + (C / 2) * (t - pM) ^ 2) t := by
      intro C t
      have h1 : HasDerivAt (fun y => y - pM) 1 t := (hasDerivAt_id t).sub_const pM
      exact ((((hasDerivAt_const t (Y_ext pM)).add (h1.const_mul (Y_ext_deriv pM))).add
        ((h1.pow 2).const_mul (Y_ext_d2 pM / 2))).add
        ((h1.pow 3).const_mul (C / 6))).congr_deriv (by ring)
    have hY_cont : ContinuousOn Y_ext (Set.Icc pLo pHi) :=
      fun t ht => (Y_ext_hasDerivAt (hd_bounds t ht).1 (hd_bounds t
        ht).2).continuousAt.continuousWithinAt
    have hp_cont : ∀ C : ℝ, ContinuousOn
        (fun y => Y_ext pM + Y_ext_deriv pM * (y - pM) + (Y_ext_d2 pM / 2) * (y - pM) ^ 2 + (C / 6)
          * (y - pM) ^ 3)
        (Set.Icc pLo pHi) := by
      intro C
      exact (((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub
        continuousOn_const))).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3)))
    rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
    · have hle_xpM : x ≤ pM := by dsimp [d] at hd_neg; linarith
      have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ hle_xpM
        ((hY_cont.sub (hp_cont L3)).mono (Set.Icc_subset_Icc hx.1 hpM.2))
        (fun t ht _ => by
          have htIcc : t ∈ Set.Icc pLo pHi := ⟨hx.1.trans ht.1.le, ht.2.le.trans hpM.2⟩
          exact ⟨_, (Y_ext_hasDerivAt (hd_bounds t htIcc).1 (hd_bounds t htIcc).2).sub (hp_deriv L3
            t),
            sub_nonneg.mpr (hYp_lo t htIcc)⟩)
      have h2 := le_of_hasDerivAt_nonneg_off_finset ∅ hle_xpM
        (((hp_cont U3).sub hY_cont).mono (Set.Icc_subset_Icc hx.1 hpM.2))
        (fun t ht _ => by
          have htIcc : t ∈ Set.Icc pLo pHi := ⟨hx.1.trans ht.1.le, ht.2.le.trans hpM.2⟩
          exact ⟨_, (hp_deriv U3 t).sub (Y_ext_hasDerivAt (hd_bounds t htIcc).1 (hd_bounds t
            htIcc).2),
            sub_nonneg.mpr (hYp_hi t htIcc)⟩)
      simp only [Pi.sub_apply] at h1 h2
      have hpL_pM : pL pM = Y_ext pM := by dsimp [pL]; ring
      have hpU_pM : pU pM = Y_ext pM := by dsimp [pU]; ring
      let r3 := Y_ext x - (Y_ext pM + Y_ext_deriv pM * d + (Y_ext_d2 pM / 2) * d ^ 2)
      have hnd_pos : 0 < (-d) ^ 3 := pow_pos (neg_pos.mpr hd_neg) 3
      have hr3_lo : (L3 / 6) * (-d) ^ 3 ≤ -r3 := by
        dsimp [r3, pL, d] at h1 hpL_pM ⊢; linarith
      have hr3_hi : -r3 ≤ (U3 / 6) * (-d) ^ 3 := by
        dsimp [r3, pU, d] at h2 hpU_pM ⊢; linarith
      have heq_div : r3 / d ^ 3 = (-r3) / (-d) ^ 3 := by
        have hd_ne : d ≠ 0 := hd_neg.ne
        field_simp [hd_ne]
      refine ⟨r3 / d ^ 3, ?_, ?_⟩
      · rw [heq_div]
        exact ⟨(le_div_iff₀ hnd_pos).mpr hr3_lo, (div_le_iff₀ hnd_pos).mpr hr3_hi⟩
      · have hd_ne : d ≠ 0 := hd_neg.ne
        dsimp [r3]
        field_simp [hd_ne]
        ring
    · refine ⟨L3 / 6, ⟨le_rfl, by linarith⟩, ?_⟩
      have hx_eq : x = pM := by dsimp [d] at hd_zero; linarith
      rw [hx_eq, hd_zero]; ring
    · have hle_pMx : pM ≤ x := by dsimp [d] at hd_pos; linarith
      have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ hle_pMx
        ((hY_cont.sub (hp_cont L3)).mono (Set.Icc_subset_Icc hpM.1 hx.2))
        (fun t ht _ => by
          have htIcc : t ∈ Set.Icc pLo pHi := ⟨hpM.1.trans ht.1.le, ht.2.le.trans hx.2⟩
          exact ⟨_, (Y_ext_hasDerivAt (hd_bounds t htIcc).1 (hd_bounds t htIcc).2).sub (hp_deriv L3
            t),
            sub_nonneg.mpr (hYp_lo t htIcc)⟩)
      have h2 := le_of_hasDerivAt_nonneg_off_finset ∅ hle_pMx
        (((hp_cont U3).sub hY_cont).mono (Set.Icc_subset_Icc hpM.1 hx.2))
        (fun t ht _ => by
          have htIcc : t ∈ Set.Icc pLo pHi := ⟨hpM.1.trans ht.1.le, ht.2.le.trans hx.2⟩
          exact ⟨_, (hp_deriv U3 t).sub (Y_ext_hasDerivAt (hd_bounds t htIcc).1 (hd_bounds t
            htIcc).2),
            sub_nonneg.mpr (hYp_hi t htIcc)⟩)
      simp only [Pi.sub_apply] at h1 h2
      have hpL_pM : pL pM = Y_ext pM := by dsimp [pL]; ring
      have hpU_pM : pU pM = Y_ext pM := by dsimp [pU]; ring
      let r3 := Y_ext x - (Y_ext pM + Y_ext_deriv pM * d + (Y_ext_d2 pM / 2) * d ^ 2)
      have hd3_pos : 0 < d ^ 3 := pow_pos hd_pos 3
      have hr3_lo : (L3 / 6) * d ^ 3 ≤ r3 := by
        dsimp [r3, pL, d] at h1 hpL_pM ⊢; linarith
      have hr3_hi : r3 ≤ (U3 / 6) * d ^ 3 := by
        dsimp [r3, pU, d] at h2 hpU_pM ⊢; linarith
      refine ⟨r3 / d ^ 3, ⟨(le_div_iff₀ hd3_pos).mpr hr3_lo, (div_le_iff₀ hd3_pos).mpr hr3_hi⟩, ?_⟩
      have hd_ne : d ≠ 0 := hd_pos.ne'
      dsimp [r3]
      field_simp [hd_ne]
      ring
  exact ⟨hz3, hz2⟩

/-! ## 3. Soundness of `bSubball`, `yAtWithWitness`, `evalYCell`, and `YValDerivTab` -/

private theorem bSubball_sound {a b : B} {x : ℝ}
    (hsub : bSubball a b = true) (ha : Bmem a x) : Bmem b x := by
  unfold bSubball at hsub
  obtain ⟨hokAB, hbounds⟩ := band_eq_true_iff.mp hsub
  obtain ⟨ha_ok, _⟩ := band_eq_true_iff.mp hokAB
  obtain ⟨hlo_blt, hhi_blt⟩ := band_eq_true_iff.mp hbounds
  have hlo_nat : b.M + a.R ≤ a.M + b.R := Nat.le_of_lt_succ (Eq.mp Nat.blt_eq hlo_blt)
  have hhi_nat : a.M + a.R ≤ b.M + b.R := Nat.le_of_lt_succ (Eq.mp Nat.blt_eq hhi_blt)
  have hloR : (b.M : ℝ) + a.R ≤ (a.M : ℝ) + b.R := by exact_mod_cast hlo_nat
  have hhiR : (a.M : ℝ) + a.R ≤ (b.M : ℝ) + b.R := by exact_mod_cast hhi_nat
  have hxa := (Bin_iff_Icc a x).mp (ha ha_ok)
  intro _
  rw [Bin_iff_Icc]
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.lbOf B.ubOf B.mid B.rad at hxa ⊢
  have hlb : ((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 - (b.R : ℝ) / 2 ^ 96 ≤
             ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 - (a.R : ℝ) / 2 ^ 96 := by
    have : ((b.M : ℝ) - b.R - ((a.M : ℝ) - a.R)) / 2 ^ 96 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le
    linarith
  have hub : ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 + (a.R : ℝ) / 2 ^ 96 ≤
             ((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 + (b.R : ℝ) / 2 ^ 96 := by
    have : 0 ≤ ((b.M : ℝ) + b.R - ((a.M : ℝ) + a.R)) / 2 ^ 96 :=
      div_nonneg (by linarith) hS.le
    linarith
  exact ⟨hlb.trans hxa.1, hxa.2.trans hub⟩

private theorem Bmem_fastPi : Bmem B.fastPi Real.pi :=
  B.fastPi_eq.symm ▸ Bmem_pi

private theorem Bmem_fastSqrtPi : Bmem B.fastSqrtPi (Real.sqrt Real.pi) :=
  B.fastSqrtPi_eq.symm ▸ Bmem_sqrtPi

private theorem Bmem_c3_1024 : Bmem c3_1024 (3 / 1024) := by
  simpa [c3_1024] using Bmem_ofRat 3 1024

private def yAtStep (T : B) (eLoM eHiM : Nat) : B :=
  let eLo : B := ⟨eLoM, 0, T.ok⟩
  let eHi : B := ⟨eHiM, 0, T.ok⟩
  B.hull ⟨eLo.M, 0, erfcinv2cOk T eLo eHi⟩ ⟨eHi.M, 0, erfcinv2cOk T eLo eHi⟩

private theorem Bmem_yAtStep {T : B} {c : ℝ} (eLoM eHiM : Nat)
    (hT : Bmem T ((Real.sqrt Real.pi / 2) * (1 - 2 * c)))
    (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (yAtStep T eLoM eHiM) (e_ext c) :=
  Bmem_erfcinv2cBracket hT rfl rfl rfl hc0 hc1

private theorem yAtWithWitness_eq (p : B) (eLoM eHiM : Nat) :
    yAtWithWitness p eLoM eHiM =
      bsel (B.exactEq p B.half) (B.one, B.zero)
        (let T := B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two p))
         (expNeg32 (B.sq (yAtStep T eLoM eHiM)),
          B.mul (B.mul B.two B.fastSqrtPi) (yAtStep T eLoM eHiM))) := rfl

private theorem yPair_of_e {eB : B} {c : ℝ} (he : Bmem eB (e_ext c)) :
    Bmem (expNeg32 (B.sq eB)) (Y_ext c) ∧
    Bmem (B.mul (B.mul B.two B.fastSqrtPi) eB) (Y_ext_deriv c) :=
  ⟨Bmem_expNeg32_aux (Bmem_sq he), Bmem_mul (Bmem_mul Bmem_two Bmem_fastSqrtPi) he⟩

private theorem bsel_pair_sound {b : Bool} {p1 p2 : B × B} {x y : ℝ}
    (h1 : b = true → Bmem p1.1 x ∧ Bmem p1.2 y)
    (h2 : b = false → Bmem p2.1 x ∧ Bmem p2.2 y) :
    Bmem (bsel b p1 p2).1 x ∧ Bmem (bsel b p1 p2).2 y := by
  cases b with
  | false => exact h2 rfl
  | true => exact h1 rfl

private theorem yAtWithWitness_sound {p : B} {c : ℝ} (eLoM eHiM : Nat)
    (hp : Bmem p c) (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (yAtWithWitness p eLoM eHiM).1 (Y_ext c) ∧
    Bmem (yAtWithWitness p eLoM eHiM).2 (Y_ext_deriv c) := by
  rw [yAtWithWitness_eq]
  refine bsel_pair_sound (fun heq => ?_) (fun _ => ?_)
  · have hc_eq : c = 1 / 2 := B.exactEq_sound heq hp Bmem_half
    have hY : Y_ext (1 / 2) = 1 := by unfold Y_ext; rw [e_ext_half]; norm_num
    have hYp : Y_ext_deriv (1 / 2) = 0 := by unfold Y_ext_deriv; rw [e_ext_half]; ring
    rw [hc_eq, hY, hYp]
    exact ⟨Bmem_one, Bmem_zero⟩
  · have hT : Bmem (B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two p)))
        ((Real.sqrt Real.pi / 2) * (1 - 2 * c)) :=
      Bmem_mul (Bmem_div Bmem_fastSqrtPi Bmem_two)
        (Bmem_sub Bmem_one (Bmem_mul Bmem_two hp))
    exact yPair_of_e (Bmem_yAtStep eLoM eHiM hT hc0 hc1)

private theorem yD3Pt_sound {yB dB : B} {c : ℝ}
    (hy : Bmem yB (Y_ext c)) (hd : Bmem dB (Y_ext_deriv c)) :
    Bmem (yD3Pt yB dB) (Y_ext_d3 c) := by
  unfold yD3Pt Y_ext_d3
  exact Bmem_div (Bmem_mul (Bmem_mul Bmem_two Bmem_fastPi) hd) (Bmem_sq hy)

private theorem Bmem_and_ok (b : B) (okPt : Bool) {x : ℝ} (h : okPt = true → Bmem b x) :
    Bmem ⟨b.M, b.R, band okPt b.ok⟩ x := by
  intro hok
  obtain ⟨hokPt, hb_ok⟩ := band_eq_true_iff.mp hok
  exact h hokPt hb_ok

private theorem evalYCell_sound {p : B} {x : ℝ} {cell : YCell}
    (hvalid : YCellValid cell) (hp : Bmem p x) :
    Bmem (evalYCell p cell).1 (Y_ext x) ∧ Bmem (evalYCell p cell).2 (Y_ext_deriv x) := by
  obtain ⟨eMLo, eMHi, eLLo, eLHi, eHLo, eHHi, hwit⟩ := hvalid
  unfold YCellValidWit at hwit
  obtain ⟨hpLo_ex, hw1⟩ := band_eq_true_iff.mp hwit
  obtain ⟨hpHi_ex, hw2⟩ := band_eq_true_iff.mp hw1
  obtain ⟨hpM_ex, hw3⟩ := band_eq_true_iff.mp hw2
  obtain ⟨hlt_lo, hw4⟩ := band_eq_true_iff.mp hw3
  obtain ⟨hle_loM, hw5⟩ := band_eq_true_iff.mp hw4
  obtain ⟨hle_Mhi, hw6⟩ := band_eq_true_iff.mp hw5
  obtain ⟨hle_half, hw7⟩ := band_eq_true_iff.mp hw6
  obtain ⟨hsub_ym, hw8⟩ := band_eq_true_iff.mp hw7
  obtain ⟨hsub_dm, hw9⟩ := band_eq_true_iff.mp hw8
  obtain ⟨hsub_c2, hw10⟩ := band_eq_true_iff.mp hw9
  obtain ⟨hsub_c3, hsub_d2⟩ := band_eq_true_iff.mp hw10
  have hpLo_R : cell.pLo.R = 0 := Nat.eq_of_beq_eq_true (band_eq_true_iff.mp hpLo_ex).2
  have hpHi_R : cell.pHi.R = 0 := Nat.eq_of_beq_eq_true (band_eq_true_iff.mp hpHi_ex).2
  have hpM_R : cell.pM.R = 0 := Nat.eq_of_beq_eq_true (band_eq_true_iff.mp hpM_ex).2
  have hpLo_mem : Bmem cell.pLo cell.pLo.mid := Bmem_mid_of_rad_zero
  have hpHi_mem : Bmem cell.pHi cell.pHi.mid := Bmem_mid_of_rad_zero
  have hpM_mem : Bmem cell.pM cell.pM.mid := Bmem_mid_of_rad_zero
  have _ := hpLo_R; have _ := hpHi_R; have _ := hpM_R
  have hlo_gt : 3 / 1024 < cell.pLo.mid := B.lt_sound hlt_lo Bmem_c3_1024 hpLo_mem
  have hlo_M : cell.pLo.mid ≤ cell.pM.mid := B.le_sound hle_loM hpLo_mem hpM_mem
  have hM_hi : cell.pM.mid ≤ cell.pHi.mid := B.le_sound hle_Mhi hpM_mem hpHi_mem
  have hhi_half : cell.pHi.mid ≤ 1 / 2 := B.le_sound hle_half hpHi_mem Bmem_half
  have hmPair := yAtWithWitness_sound eMLo eMHi hpM_mem
    (hlo_gt.le.trans hlo_M) (hM_hi.trans hhi_half)
  have hlPair := yAtWithWitness_sound eLLo eLHi hpLo_mem
    hlo_gt.le ((hlo_M.trans hM_hi).trans hhi_half)
  have hhPair := yAtWithWitness_sound eHLo eHHi hpHi_mem
    (hlo_gt.le.trans (hlo_M.trans hM_hi)) hhi_half
  have hym : Bmem cell.ym (Y_ext cell.pM.mid) := bSubball_sound hsub_ym hmPair.1
  have hdm : Bmem cell.dm (Y_ext_deriv cell.pM.mid) := bSubball_sound hsub_dm hmPair.2
  have hc2 : Bmem cell.c2 (Y_ext_d2 cell.pM.mid / 2) := by
    have hdiv : -(Real.pi / Y_ext cell.pM.mid) = Y_ext_d2 cell.pM.mid / 2 := by
      unfold Y_ext_d2; ring
    rw [← hdiv]
    exact bSubball_sound hsub_c2 (Bmem_neg (Bmem_div Bmem_fastPi hmPair.1))
  have hd3H := yD3Pt_sound hhPair.1 hhPair.2
  have hd3L := yD3Pt_sound hlPair.1 hlPair.2
  unfold evalYCell
  dsimp only []
  have hmain : band (B.le cell.pLo p) (B.le p cell.pHi) = true →
      let d := B.sub p cell.pM
      Bmem (B.add cell.ym (B.mul d (B.add cell.dm (B.mul d (B.add cell.c2 (B.mul d cell.c3Iv))))))
        (Y_ext x) ∧
      Bmem (B.add cell.dm (B.mul d (B.add (B.mul B.two cell.c2) (B.mul d cell.d2Iv)))) (Y_ext_deriv
        x) := by
    intro hdom
    obtain ⟨hle1, hle2⟩ := band_eq_true_iff.mp hdom
    have hx_lo : cell.pLo.mid ≤ x := B.le_sound hle1 hpLo_mem hp
    have hx_hi : x ≤ cell.pHi.mid := B.le_sound hle2 hp hpHi_mem
    obtain ⟨⟨z3, hz3_mem, hY_eq⟩, ⟨z2, hz2_mem, hYp_eq⟩⟩ :=
      Y_ext_taylor_enclosure hlo_gt hhi_half ⟨hlo_M, hM_hi⟩ ⟨hx_lo, hx_hi⟩
    have hd3_z3 : Bmem (B.hull (yD3Pt (yAtWithWitness cell.pHi eHLo eHHi).1 (yAtWithWitness
      cell.pHi eHLo eHHi).2)
                               (yD3Pt (yAtWithWitness cell.pLo eLLo eLHi).1 (yAtWithWitness
                                 cell.pLo eLLo eLHi).2))
        (6 * z3) := by
      refine Bmem_hull hd3H hd3L ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
      · linarith [hz3_mem.1]
      · linarith [hz3_mem.2]
    have hd3_z2 : Bmem (B.hull (yD3Pt (yAtWithWitness cell.pHi eHLo eHHi).1 (yAtWithWitness
      cell.pHi eHLo eHHi).2)
                               (yD3Pt (yAtWithWitness cell.pLo eLLo eLHi).1 (yAtWithWitness
                                 cell.pLo eLLo eLHi).2))
        (2 * z2) := by
      refine Bmem_hull hd3H hd3L ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
      · linarith [hz2_mem.1]
      · linarith [hz2_mem.2]
    have hc3_mem : Bmem cell.c3Iv z3 := by
      have h6 : (6 * z3) / 6 = z3 := by ring
      rw [← h6]
      exact bSubball_sound hsub_c3 (Bmem_div hd3_z3 Bmem_six)
    have hd2_mem : Bmem cell.d2Iv z2 := by
      have h2 : (2 * z2) / 2 = z2 := by ring
      rw [← h2]
      exact bSubball_sound hsub_d2 (Bmem_div hd3_z2 Bmem_two)
    have hd_mem : Bmem (B.sub p cell.pM) (x - cell.pM.mid) := Bmem_sub hp hpM_mem
    have h2c2 : Bmem (B.mul B.two cell.c2) (Y_ext_d2 cell.pM.mid) := by
      have h2 : 2 * (Y_ext_d2 cell.pM.mid / 2) = Y_ext_d2 cell.pM.mid := by ring
      rw [← h2]
      exact Bmem_mul Bmem_two hc2
    dsimp only []
    rw [hY_eq, hYp_eq]
    exact ⟨Bmem_add hym (Bmem_mul hd_mem (Bmem_add hdm (Bmem_mul hd_mem (Bmem_add hc2 (Bmem_mul
      hd_mem hc3_mem))))),
           Bmem_add hdm (Bmem_mul hd_mem (Bmem_add h2c2 (Bmem_mul hd_mem hd2_mem)))⟩
  exact ⟨Bmem_and_ok _ _ (fun h => (hmain h).1), Bmem_and_ok _ _ (fun h => (hmain h).2)⟩

theorem YValDerivTab_ext_sound {p : B} {c : ℝ} (hp : Bmem p c) :
    Bmem (YValDerivTab p).1 (Y_ext c) ∧ Bmem (YValDerivTab p).2 (Y_ext_deriv c) := by
  unfold YValDerivTab
  cases heq : B.exactEq p B.half
  · rw [bsel_false]
    exact evalYCell_sound (lookupYCell_valid p) hp
  · rw [bsel_true]
    dsimp only []
    have hc_eq : c = 1 / 2 := B.exactEq_sound heq hp Bmem_half
    have hY : Y_ext (1 / 2) = 1 := by unfold Y_ext; rw [e_ext_half]; norm_num
    have hYp : Y_ext_deriv (1 / 2) = 0 := by unfold Y_ext_deriv; rw [e_ext_half]; ring
    rw [hc_eq, hY, hYp]
    exact ⟨Bmem_one, Bmem_zero⟩

theorem YValLeftTab_ext_sound {p : B} {c : ℝ} (hp : Bmem p c) :
    Bmem (YValLeftTab p) (Y_ext c) :=
  (YValDerivTab_ext_sound hp).1

theorem YValDerivTab_sound {p : B} {c : ℝ} (hp : Bmem p c) (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (YValDerivTab p).1 (Y_iso c) ∧ Bmem (YValDerivTab p).2 (Y_iso_deriv c) := by
  rw [Y_iso_eq_Y_ext hc0 hc1, Y_iso_deriv_eq_Y_ext_deriv hc0 hc1]
  exact YValDerivTab_ext_sound hp

/-! ## 4. Soundness of `SValDerivPtTab` and `SD2EnclTab` -/

private theorem cA1_exact : cA1.ok = true ∧ cA1.R = 0 ∧ cA1.mid = a1_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA1 (by decide +kernel))).symm

private theorem cA2_exact : cA2.ok = true ∧ cA2.R = 0 ∧ cA2.mid = a2_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA2 (by decide +kernel))).symm

private theorem half_exact_R : B.half.ok = true ∧ B.half.R = 0 ∧ B.half.mid = 1 / 2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_half (by decide +kernel))).symm

private theorem Bmem_fastKap0Iso : Bmem fastKap0Iso kap0_iso_real :=
  fastKap0Iso_eq.symm ▸ Bmem_kap0Iso

private theorem Bmem_fastRhoIso : Bmem fastRhoIso rho_iso_real :=
  fastRhoIso_eq.symm ▸ Bmem_rhoIso

private theorem Bmem_fastCY1 : Bmem fastCY1 (Y_iso a1_iso) :=
  fastCY1_eq.symm ▸ Bmem_cY1

private theorem Bmem_fastCY1p : Bmem fastCY1p (Y_iso_deriv a1_iso) :=
  fastCY1p_eq.symm ▸ Bmem_cY1p

private theorem S_iso_left_piece2 {w : ℝ} (hw1 : a1_iso ≤ w) (hw2 : w ≤ a2_iso) :
    S_iso_left w = kap0_iso_real * w - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (w -
      a1_iso) - Y_iso w) ∧
    S_iso_deriv_left w = kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv w) := by
  unfold S_iso_left S_iso_deriv_left
  rcases hw1.eq_or_lt with rfl | hgt1
  · simp only [le_refl, ↓reduceIte]
    exact ⟨by ring, by ring⟩
  · simp [not_le.mpr hgt1, hw2]

private theorem S_iso_left_piece3 {w : ℝ} (hw2 : a2_iso ≤ w) (hw_half : w ≤ 1 / 2) :
    S_iso_left w = Y_iso w ∧ S_iso_deriv_left w = Y_iso_deriv w := by
  have ha1 : a1_iso ≤ w := by unfold a1_iso a2_iso at *; linarith
  have hsv : S_iso_left w = Y_iso w := by
    have h := S_iso_eq_Y_ext_mid hw2 (by linarith)
    unfold S_iso at h; rw [ite_eq_left hw_half] at h
    exact h.trans (Y_iso_eq_Y_ext ha1 hw_half).symm
  have hsd : S_iso_deriv_left w = Y_iso_deriv w := by
    have h := S_iso_deriv_eq_Y_ext_deriv_mid hw2 (by linarith)
    unfold S_iso_deriv at h; rw [ite_eq_left hw_half] at h
    exact h.trans (Y_iso_deriv_eq_Y_ext_deriv ha1 hw_half).symm
  exact ⟨hsv, hsd⟩

private theorem bor_false_left (b : Bool) : bor false b = b := by cases b <;> rfl
private theorem band_true_left (b : Bool) : band true b = b := by cases b <;> rfl

private theorem sDirectLeftTab_sound {isRight : Bool} {p : B} {w : ℝ}
    (hp : Bmem p w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2)
    (hguard : bor (B.le p cA1) (bor (band (B.le cA1 p) (B.le p cA2)) (band (B.le cA2 p) (B.le p
      B.half))) = true) :
    let (sv, sdv) := sDirectLeftTab isRight p
    Bmem sv (S_iso_left w) ∧
    Bmem sdv (if isRight then -S_iso_deriv_left w else S_iso_deriv_left w) := by
  have _ := hw0
  suffices hleft :
      let resLeft : B × B :=
        bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
          (let yp := YValDerivTab p
           bsel (B.le cA2 p) yp
             (B.sub (B.mul fastKap0Iso p)
                (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
              B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))
      Bmem resLeft.1 (S_iso_left w) ∧ Bmem resLeft.2 (S_iso_deriv_left w) by
    unfold sDirectLeftTab
    dsimp only [] at hleft ⊢
    refine ⟨hleft.1, ?_⟩
    cases isRight
    · simp only [bsel_false, Bool.false_eq_true, ↓reduceIte]; exact hleft.2
    · simp only [bsel_true, ↓reduceIte]; exact Bmem_neg hleft.2
  dsimp only []
  cases hle1 : B.le p cA1
  · rw [bsel_false]
    rw [hle1, bor_false_left] at hguard
    have ha1_le : a1_iso ≤ w := by
      rcases bor_eq_true_iff.mp hguard with h12 | h23
      · exact B.le_sound (band_eq_true_iff.mp h12).1 Bmem_cA1 hp
      · have ha2_le := B.le_sound (band_eq_true_iff.mp h23).1 Bmem_cA2 hp
        unfold a1_iso a2_iso at *; linarith
    have hyp := YValDerivTab_sound hp ha1_le hw1
    cases hle2 : B.le cA2 p
    · rw [bsel_false]
      have hw_le2 : w ≤ a2_iso := by
        rcases bor_eq_true_iff.mp hguard with h12 | h23
        · exact B.le_sound (band_eq_true_iff.mp h12).2 hp Bmem_cA2
        · have ht := (band_eq_true_iff.mp h23).1
          rw [hle2] at ht; cases ht
      obtain ⟨hsv, hsd⟩ := S_iso_left_piece2 ha1_le hw_le2
      rw [hsv, hsd]
      exact ⟨Bmem_sub (Bmem_mul Bmem_fastKap0Iso hp)
          (Bmem_mul Bmem_fastRhoIso
            (Bmem_sub (Bmem_add Bmem_fastCY1 (Bmem_mul Bmem_fastCY1p (Bmem_sub hp Bmem_cA1)))
              hyp.1)),
        Bmem_sub Bmem_fastKap0Iso (Bmem_mul Bmem_fastRhoIso (Bmem_sub Bmem_fastCY1p hyp.2))⟩
    · rw [bsel_true]
      have hw_ge2 : a2_iso ≤ w := B.le_sound hle2 Bmem_cA2 hp
      obtain ⟨hsv, hsd⟩ := S_iso_left_piece3 hw_ge2 hw1
      rw [hsv, hsd]
      exact hyp
  · rw [bsel_true]
    have hw_le1 : w ≤ a1_iso := B.le_sound hle1 hp Bmem_cA1
    have hsv : S_iso_left w = kap0_iso_real * w := by unfold S_iso_left; rw [ite_eq_left hw_le1]
    have hsd : S_iso_deriv_left w = kap0_iso_real := by
      unfold S_iso_deriv_left
      rw [ite_eq_left hw_le1]
    rw [hsv, hsd]
    exact ⟨Bmem_mul Bmem_fastKap0Iso hp, Bmem_fastKap0Iso⟩

private theorem SValDerivExactPtTab_sound {p0 : B} {x : ℝ} (hx : Bmem p0 x) :
    let (vB, dB) := SValDerivExactPtTab p0
    Bmem vB (S_iso x) ∧ Bmem dB (S_iso_deriv x) := by
  unfold SValDerivExactPtTab
  dsimp only []
  have hmain : band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one))) = true →
      let isRight := B.lt B.half p0
      let p := bsel isRight (B.sub B.one p0) p0
      let resLeft : B × B :=
        bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
          (bsel (B.exactEq p B.half) (B.one, B.zero)
            (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
              (let yp := YValDerivTab p
               bsel (B.le cA2 p) yp
                 (B.sub (B.mul fastKap0Iso p)
                    (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
                  B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))
      Bmem resLeft.1 (S_iso x) ∧
      Bmem (bsel isRight (B.neg resLeft.2) resLeft.2) (S_iso_deriv x) := by
    intro hokPt
    obtain ⟨hp0_ok, h1⟩ := band_eq_true_iff.mp hokPt
    obtain ⟨hbeqR, h2⟩ := band_eq_true_iff.mp h1
    obtain ⟨hnn, hle1⟩ := band_eq_true_iff.mp h2
    have hp0_R : p0.R = 0 := Nat.eq_of_beq_eq_true hbeqR
    have hx0 : 0 ≤ x := B.nonneg_sound hnn hx
    have hx1 : x ≤ 1 := B.le_sound hle1 hx Bmem_one
    have hsRes : ∀ (p : B) (w : ℝ), p.ok = true → p.R = 0 → Bmem p w → 0 ≤ w → w ≤ 1 / 2 →
        let resLeft : B × B :=
          bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
            (bsel (B.exactEq p B.half) (B.one, B.zero)
              (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
                (let yp := YValDerivTab p
                 bsel (B.le cA2 p) yp
                   (B.sub (B.mul fastKap0Iso p)
                      (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1)))
                        yp.1)),
                    B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))
        Bmem resLeft.1 (S_iso_left w) ∧ Bmem resLeft.2 (S_iso_deriv_left w) := by
      intro p w hp_ok hp_R hp _ hw1
      dsimp only []
      cases heq0 : B.exactEq p B.zero
      · rw [bsel_false]
        cases heqH : B.exactEq p B.half
        · rw [bsel_false]
          cases hleA1 : B.le p cA1
          · rw [bsel_false]
            have hw_gt1 : a1_iso < w :=
              le_false_of_rad_zero hp_ok cA1_exact.1 hp_R cA1_exact.2.1 hp Bmem_cA1 hleA1
            have hyp := YValDerivTab_sound hp hw_gt1.le hw1
            cases hleA2 : B.le cA2 p
            · rw [bsel_false]
              have hw_lt2 : w < a2_iso :=
                le_false_of_rad_zero cA2_exact.1 hp_ok cA2_exact.2.1 hp_R Bmem_cA2 hp hleA2
              obtain ⟨hsv, hsd⟩ := S_iso_left_piece2 hw_gt1.le hw_lt2.le
              rw [hsv, hsd]
              exact ⟨Bmem_sub (Bmem_mul Bmem_fastKap0Iso hp)
                  (Bmem_mul Bmem_fastRhoIso
                    (Bmem_sub (Bmem_add Bmem_fastCY1 (Bmem_mul Bmem_fastCY1p (Bmem_sub hp
                      Bmem_cA1))) hyp.1)),
                Bmem_sub Bmem_fastKap0Iso (Bmem_mul Bmem_fastRhoIso (Bmem_sub Bmem_fastCY1p hyp.2))⟩
            · rw [bsel_true]
              have hw_ge2 : a2_iso ≤ w := B.le_sound hleA2 Bmem_cA2 hp
              obtain ⟨hsv, hsd⟩ := S_iso_left_piece3 hw_ge2 hw1
              rw [hsv, hsd]
              exact hyp
          · rw [bsel_true]
            have hw_le1 : w ≤ a1_iso := B.le_sound hleA1 hp Bmem_cA1
            have hsv : S_iso_left w = kap0_iso_real * w := by
              unfold S_iso_left
              rw [ite_eq_left hw_le1]
            have hsd : S_iso_deriv_left w = kap0_iso_real := by
              unfold S_iso_deriv_left
              rw [ite_eq_left hw_le1]
            rw [hsv, hsd]
            exact ⟨Bmem_mul Bmem_fastKap0Iso hp, Bmem_fastKap0Iso⟩
        · rw [bsel_true]
          have hw_eq : w = 1 / 2 := B.exactEq_sound heqH hp Bmem_half
          obtain ⟨hsv, hsd⟩ := S_iso_left_piece3 (by unfold a2_iso; norm_num) le_rfl
          have hyH : Y_iso (1 / 2) = 1 := by
            rw [Y_iso_eq_Y_ext (by unfold a1_iso; norm_num) le_rfl]; unfold Y_ext; rw [e_ext_half];
              norm_num
          have hypH : Y_iso_deriv (1 / 2) = 0 := by
            rw [Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso; norm_num) le_rfl]; unfold
              Y_ext_deriv; rw [e_ext_half]; ring
          rw [hw_eq, hsv, hsd, hyH, hypH]
          exact ⟨Bmem_one, Bmem_zero⟩
      · rw [bsel_true]
        have hw_eq : w = 0 := B.exactEq_sound heq0 hp Bmem_zero
        have hzero : (0 : ℝ) ≤ a1_iso := by unfold a1_iso; norm_num
        have hsv : S_iso_left 0 = 0 := by
          unfold S_iso_left
          rw [ite_eq_left hzero, mul_zero]
        have hsd : S_iso_deriv_left 0 = kap0_iso_real := by
          unfold S_iso_deriv_left
          rw [ite_eq_left hzero]
        rw [hw_eq, hsv, hsd]
        exact ⟨Bmem_zero, Bmem_fastKap0Iso⟩
    dsimp only []
    cases hisR : B.lt B.half p0
    · simp only [bsel_false]
      have hx_half : x ≤ 1 / 2 :=
        lt_false_of_rad_zero half_exact_R.1 hp0_ok half_exact_R.2.1 hp0_R Bmem_half hx hisR
      have hsv : S_iso x = S_iso_left x := by unfold S_iso; rw [ite_eq_left hx_half]
      have hsd : S_iso_deriv x = S_iso_deriv_left x := by
        unfold S_iso_deriv
        rw [ite_eq_left hx_half]
      rw [hsv, hsd]
      exact hsRes p0 x hp0_ok hp0_R hx hx0 hx_half
    · simp only [bsel_true]
      have hx_gt : 1 / 2 < x := B.lt_sound hisR Bmem_half hx
      obtain ⟨hsub_ok, hsub_R⟩ := sub_one_rad_zero hp0_ok hp0_R hx hx1
      have hres := hsRes (B.sub B.one p0) (1 - x) hsub_ok hsub_R (Bmem_sub Bmem_one hx) (by
        linarith) (by linarith)
      have hsv : S_iso x = S_iso_left (1 - x) := by
        unfold S_iso
        rw [ite_eq_right (not_le.mpr hx_gt)]
      have hsd : S_iso_deriv x = -S_iso_deriv_left (1 - x) := by
        unfold S_iso_deriv
        rw [ite_eq_right (not_le.mpr hx_gt)]
      rw [hsv, hsd]
      exact ⟨hres.1, Bmem_neg hres.2⟩
  exact ⟨Bmem_and_ok _ _ (fun h => (hmain h).1), Bmem_and_ok _ _ (fun h => (hmain h).2)⟩

private theorem SValDerivExactPtTab_ok_false {p0 : B} (h : p0.ok = false) :
    (SValDerivExactPtTab p0).1.ok = false ∧ (SValDerivExactPtTab p0).2.ok = false := by
  unfold SValDerivExactPtTab
  rw [h]
  exact ⟨rfl, rfl⟩

private theorem mk_M_raw (M R : Nat) (k : Bool) : (B.mk M R k).M = M := rfl
private theorem mk_R_raw (M R : Nat) (k : Bool) : (B.mk M R k).R = R := rfl
private theorem mk_ok_raw (M R : Nat) (k : Bool) : (B.mk M R k).ok = k := rfl

private theorem lower01_eq_mk (a : B) :
    a.lower01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.loNat a))) 0 a.ok := rfl
private theorem upper01_eq_mk (a : B) :
    a.upper01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.hiNat a))) 0 a.ok := rfl

private theorem lower01_ok (a : B) : (a.lower01).ok = a.ok :=
  (congrArg B.ok (lower01_eq_mk a)).trans (mk_ok_raw _ _ _)
private theorem upper01_ok (a : B) : (a.upper01).ok = a.ok :=
  (congrArg B.ok (upper01_eq_mk a)).trans (mk_ok_raw _ _ _)
private theorem lower01_R (a : B) : (a.lower01).R = 0 :=
  (congrArg B.R (lower01_eq_mk a)).trans (mk_R_raw _ _ _)
private theorem upper01_R (a : B) : (a.upper01).R = 0 :=
  (congrArg B.R (upper01_eq_mk a)).trans (mk_R_raw _ _ _)
private theorem lower01_M_raw (a : B) :
    (a.lower01).M = Nat.add B.cO (B.natMin B.cS (B.loNat a)) :=
  (congrArg B.M (lower01_eq_mk a)).trans (mk_M_raw _ _ _)
private theorem upper01_M_raw (a : B) :
    (a.upper01).M = Nat.add B.cO (B.natMin B.cS (B.hiNat a)) :=
  (congrArg B.M (upper01_eq_mk a)).trans (mk_M_raw _ _ _)

private theorem svdFallbackTab_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let cl := cB.lower01
    let ch := cB.upper01
    let res :=
      bsel (B.exactEq cl ch) (SValDerivExactPtTab cl)
        (let pl := SValDerivExactPtTab cl
         let ph := SValDerivExactPtTab ch
         let lo := B.min pl.1 ph.1
         let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)
         (B.hull lo hi, B.hull ph.2 pl.2))
    Bmem res.1 (S_iso c) ∧ Bmem res.2 (S_iso_deriv c) := by
  dsimp only []
  cases hc_ok : cB.ok
  · have hcl_ok : cB.lower01.ok = false := hc_ok
    obtain ⟨hpl1, hpl2⟩ := SValDerivExactPtTab_ok_false hcl_ok
    cases B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : (SValDerivExactPtTab cB.lower01).1.ok = true :=
          (band_eq_true_iff.mp (band_eq_true_iff.mp h).1).1
        rw [hpl1] at h1; cases h1
      · have h2 : (SValDerivExactPtTab cB.lower01).2.ok = true :=
          (band_eq_true_iff.mp h).2
        rw [hpl2] at h2; cases h2
    · rw [bsel_true]
      exact ⟨fun h => (by rw [hpl1] at h; cases h), fun h => (by rw [hpl2] at h; cases h)⟩
  · obtain ⟨hcl_ok_eq, hch_ok_eq, _, _, hcl0, hcl_le, hch_ge, hch1⟩ :=
      B.lower01_upper01_spec (hc hc_ok) hc0 hc1
    have hcl_ok : cB.lower01.ok = true := hcl_ok_eq.trans hc_ok
    have hch_ok : cB.upper01.ok = true := hch_ok_eq.trans hc_ok
    have hcl_R : cB.lower01.R = 0 := lower01_R cB
    have hch_R : cB.upper01.R = 0 := upper01_R cB
    have hpl := SValDerivExactPtTab_sound (p0 := cB.lower01) Bmem_mid_of_rad_zero
    have hph := SValDerivExactPtTab_sound (p0 := cB.upper01) Bmem_mid_of_rad_zero
    cases heq : B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      have hpl1 : Bmem (SValDerivExactPtTab cB.lower01).1 (S_iso cB.lower01.mid) := hpl.1
      have hpl2 : Bmem (SValDerivExactPtTab cB.lower01).2 (S_iso_deriv cB.lower01.mid) := hpl.2
      have hph1 : Bmem (SValDerivExactPtTab cB.upper01).1 (S_iso cB.upper01.mid) := hph.1
      have hph2 : Bmem (SValDerivExactPtTab cB.upper01).2 (S_iso_deriv cB.upper01.mid) := hph.2
      refine ⟨?_, ?_⟩
      · have hlo_mem := Bmem_min hpl1 hph1
        have hlo_le : min (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) ≤ S_iso c :=
          S_iso_concaveOn.min_le_of_mem_Icc ⟨hcl0, by linarith⟩ ⟨by linarith, hch1⟩ ⟨hcl_le, hch_ge⟩
        cases hstrad : band (B.lt cB.lower01 B.half) (B.lt B.half cB.upper01)
        · rw [bsel_false]
          have hhi_le : S_iso c ≤ max (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) := by
            cases hlt1 : B.lt cB.lower01 B.half
            · have hge_half : 1 / 2 ≤ cB.lower01.mid :=
                lt_false_of_rad_zero hcl_ok half_exact_R.1 hcl_R half_exact_R.2.1
                  Bmem_mid_of_rad_zero Bmem_half hlt1
              exact (S_iso_antitoneOn_right ⟨hge_half, by linarith⟩ ⟨by linarith, hc1⟩ hcl_le).trans
                (le_max_left _ _)
            · rw [hlt1, band_true_left] at hstrad
              have hle_half : cB.upper01.mid ≤ 1 / 2 :=
                lt_false_of_rad_zero half_exact_R.1 hch_ok half_exact_R.2.1 hch_R
                  Bmem_half Bmem_mid_of_rad_zero hstrad
              exact (S_iso_strictMonoOn_left.monotoneOn ⟨hc0, by linarith⟩ ⟨by linarith, hle_half⟩
                hch_ge).trans
                (le_max_right _ _)
          exact Bmem_hull hlo_mem (Bmem_max hpl1 hph1)
            ⟨(min_le_left _ _).trans hlo_le, hhi_le.trans (le_max_right _ _)⟩
        · rw [bsel_true]
          exact Bmem_hull hlo_mem Bmem_one
            ⟨(min_le_left _ _).trans hlo_le, (S_iso_le_one hc0 hc1).trans (le_max_right _ _)⟩
      · exact Bmem_hull hph2 hpl2
          ⟨(min_le_left _ _).trans (S_iso_deriv_antitoneOn ⟨hc0, hc1⟩ ⟨by linarith, hch1⟩ hch_ge),
           (S_iso_deriv_antitoneOn ⟨hcl0, by linarith⟩ ⟨hc0, hc1⟩ hcl_le).trans (le_max_right _ _)⟩
    · rw [bsel_true]
      have heqm : cB.lower01.mid = cB.upper01.mid :=
        B.exactEq_sound heq Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hce : c = cB.lower01.mid := by linarith
      rw [hce]
      exact hpl

theorem SValDerivPtTab_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let (vB, dB) := SValDerivPtTab cB
    Bmem vB (S_iso c) ∧ Bmem dB (S_iso_deriv c) := by
  dsimp only []
  unfold SValDerivPtTab
  cases hleft : band (B.nonneg cB) (B.le cB B.half)
  · rw [bsel_false]
    cases hright : band (B.le B.half cB) (B.le cB B.one)
    · rw [bsel_false]
      exact svdFallbackTab_sound hc hc0 hc1
    · rw [bsel_true]
      dsimp only []
      cases hgR : band (B.nonneg (B.sub B.one cB))
          (bor (B.le (B.sub B.one cB) cA1)
            (bor (band (B.le cA1 (B.sub B.one cB)) (B.le (B.sub B.one cB) cA2))
                 (band (B.le cA2 (B.sub B.one cB)) (B.le (B.sub B.one cB) B.half))))
      · rw [bsel_false]
        exact svdFallbackTab_sound hc hc0 hc1
      · rw [bsel_true]
        obtain ⟨hle_half_c, hle_c_one⟩ := band_eq_true_iff.mp hright
        obtain ⟨hnn_p, hbor_p⟩ := band_eq_true_iff.mp hgR
        have hc_ge_half : 1 / 2 ≤ c := B.le_sound hle_half_c Bmem_half hc
        have _ := B.le_sound hle_c_one hc Bmem_one
        have hp_mem : Bmem (B.sub B.one cB) (1 - c) := Bmem_sub Bmem_one hc
        have h1mc_nn : 0 ≤ 1 - c := B.nonneg_sound hnn_p hp_mem
        have h1mc_half : 1 - c ≤ 1 / 2 := by linarith
        have hdir := sDirectLeftTab_sound (isRight := true) hp_mem h1mc_nn h1mc_half hbor_p
        dsimp only [↓reduceIte] at hdir
        have hsv : S_iso c = S_iso_left (1 - c) := by
          rw [← S_iso_symm c]; unfold S_iso; rw [ite_eq_left h1mc_half]
        have hsd : S_iso_deriv c = -S_iso_deriv_left (1 - c) := by
          have h := S_iso_deriv_symm c
          nth_rw 1 [S_iso_deriv] at h
          rw [ite_eq_left h1mc_half] at h
          linarith
        rw [hsv, hsd]
        exact hdir
  · rw [bsel_true]
    cases hgL : bor (B.le cB cA1)
        (bor (band (B.le cA1 cB) (B.le cB cA2)) (band (B.le cA2 cB) (B.le cB B.half)))
    · rw [bsel_false]
      exact svdFallbackTab_sound hc hc0 hc1
    · rw [bsel_true]
      obtain ⟨_, hle_c_half⟩ := band_eq_true_iff.mp hleft
      have hc_half : c ≤ 1 / 2 := B.le_sound hle_c_half hc Bmem_half
      have hdir := sDirectLeftTab_sound (isRight := false) hc hc0 hc_half hgL
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hdir
      have hsv : S_iso c = S_iso_left c := by unfold S_iso; rw [ite_eq_left hc_half]
      have hsd : S_iso_deriv c = S_iso_deriv_left c := by
        unfold S_iso_deriv
        rw [ite_eq_left hc_half]
      rw [hsv, hsd]
      exact hdir

/-! ## 5. Soundness of `SD2EnclTab` (Zero `.ok`/`invV` Proofs via `mergeInit`) -/

private theorem natMin_eq_right_of_le {x y : ℕ} (h : y ≤ x) : B.natMin x y = y := by
  unfold B.natMin
  cases hb : Nat.blt x y
  · rfl
  · exfalso; exact Nat.not_lt_of_ge h (Eq.mp Nat.blt_eq hb)

private theorem lower01_mid_eq_lbOf {a : B} (h0 : 0 ≤ a.lbOf) (h1 : a.lbOf ≤ 1) :
    (a.lower01).mid = a.lbOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := lower01_M_raw a
  unfold B.loNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.lbOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n + a.R ≤ a.M := by
    have hR : (cO_n : ℝ) + a.R ≤ a.M := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : a.M - (cO_n + a.R) ≤ cS_n := by
    have hR : ((a.M - (cO_n + a.R) : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem upper01_mid_eq_ubOf {a : B} (h0 : 0 ≤ a.ubOf) (h1 : a.ubOf ≤ 1) :
    (a.upper01).mid = a.ubOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := upper01_M_raw a
  unfold B.hiNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.ubOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n ≤ a.M + a.R := by
    have hR : (cO_n : ℝ) ≤ (a.M : ℝ) + a.R := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : (a.M + a.R) - cO_n ≤ cS_n := by
    have hR : (((a.M + a.R) - cO_n : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem lt_true_of_rad_zero {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0) (hlt : a.mid < b.mid) :
    B.lt a b = true := by
  unfold B.mid at hlt
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hM : (a.M : ℝ) < b.M := by linarith [(div_lt_div_iff_of_pos_right hS).mp hlt]
  have hMnat : a.M < b.M := (Nat.cast_lt (α := ℝ)).mp hM
  unfold B.lt
  rw [ha_ok, hb_ok, ha_R, hb_R]
  simp only [band, Nat.add_eq, Nat.add_zero]
  rw [Nat.blt_eq.mpr hMnat]

private theorem sd2_wPair_spec {ul uh : B} {u : ℝ}
    (hul_ok : ul.ok = true) (huh_ok : uh.ok = true)
    (hul_R : ul.R = 0) (huh_R : uh.R = 0)
    (hul0 : 0 ≤ ul.mid) (hul_u : ul.mid ≤ u) (hu_uh : u ≤ uh.mid) (huh1 : uh.mid ≤ 1) :
    let wPair :=
      bsel (B.le uh B.half) (ul, uh)
        (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
          ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
    let w := if u ≤ 1 / 2 then u else 1 - u
    wPair.1.ok = true ∧ wPair.2.ok = true ∧ wPair.1.R = 0 ∧ wPair.2.R = 0 ∧
    0 ≤ wPair.1.mid ∧ wPair.1.mid ≤ w ∧ w ≤ wPair.2.mid ∧ wPair.2.mid ≤ 1 / 2 := by
  dsimp only []
  cases hle1 : B.le uh B.half
  · rw [bsel_false]
    obtain ⟨h1uh_ok, h1uh_R⟩ := sub_one_rad_zero huh_ok huh_R Bmem_mid_of_rad_zero huh1
    obtain ⟨h1uh_lo_ok_eq, _, _, _, h1uh_lo0, h1uh_lo_le, _, _⟩ :=
      B.lower01_upper01_spec (Bmem_sub Bmem_one Bmem_mid_of_rad_zero h1uh_ok)
        (by linarith) (by linarith)
    have h1uh_lo_ok : (B.sub B.one uh).lower01.ok = true := h1uh_lo_ok_eq.trans h1uh_ok
    cases hle2 : B.le B.half ul
    · rw [bsel_false]
      have hmin_mem := Bmem_min (a := ul) (b := (B.sub B.one uh).lower01)
        Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hmin_ok : (B.min ul (B.sub B.one uh).lower01).ok = true := by
        change band ul.ok (B.sub B.one uh).lower01.ok = true
        rw [hul_ok, h1uh_lo_ok]; rfl
      have hmin_ge0 : 0 ≤ min ul.mid (B.sub B.one uh).lower01.mid := le_min hul0 h1uh_lo0
      have hmin_le_w : min ul.mid (B.sub B.one uh).lower01.mid ≤ (if u ≤ 1 / 2 then u else 1 - u)
        := by
        split_ifs with hu_half
        · exact (min_le_left _ _).trans hul_u
        · exact (min_le_right _ _).trans (h1uh_lo_le.trans (by linarith))
      have hw_le_half : (if u ≤ 1 / 2 then u else 1 - u) ≤ 1 / 2 := by
        split_ifs with hu_half <;> linarith
      obtain ⟨hwLo_ok_eq, _, _, _, hwLo0, hwLo_le, _, _⟩ :=
        B.lower01_upper01_spec (hmin_mem hmin_ok) hmin_ge0 (hmin_le_w.trans (by linarith))
      exact ⟨hwLo_ok_eq.trans hmin_ok, half_exact_R.1, rfl, half_exact_R.2.1,
        hwLo0, hwLo_le.trans hmin_le_w, hw_le_half.trans half_exact_R.2.2.symm.le,
        half_exact_R.2.2.le⟩
    · rw [bsel_true]
      have hul_ge_half : 1 / 2 ≤ ul.mid :=
        B.le_sound hle2 Bmem_half Bmem_mid_of_rad_zero
      obtain ⟨h1ul_ok, h1ul_R⟩ :=
        sub_one_rad_zero hul_ok hul_R Bmem_mid_of_rad_zero (hu_uh.trans huh1 |>.trans' hul_u)
      have h1ul_mid : (B.sub B.one ul).mid = 1 - ul.mid :=
        (eq_mid_of_Bin_rad_zero h1ul_R ((Bmem_sub Bmem_one Bmem_mid_of_rad_zero) h1ul_ok)).symm
      have h1ul_rad : (B.sub B.one ul).rad = 0 := by unfold B.rad; rw [h1ul_R]; simp
      have h1ul_ub : (B.sub B.one ul).ubOf = 1 - ul.mid := by
        unfold B.ubOf; rw [h1ul_mid, h1ul_rad, add_zero]
      have hwHi_mid : (B.sub B.one ul).upper01.mid = 1 - ul.mid := by
        rw [upper01_mid_eq_ubOf (by rw [h1ul_ub]; linarith) (by rw [h1ul_ub]; linarith), h1ul_ub]
      have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = 1 - u := by
        split_ifs with hu_half <;> linarith
      rw [hw_eq]
      have h1ul_hi_ok : (B.sub B.one ul).upper01.ok = true := (upper01_ok _).trans h1ul_ok
      exact ⟨h1uh_lo_ok, h1ul_hi_ok, lower01_R _, upper01_R _, h1uh_lo0,
        h1uh_lo_le.trans (by linarith), by rw [hwHi_mid]; linarith, by rw [hwHi_mid]; linarith⟩
  · rw [bsel_true]
    have huh_half : uh.mid ≤ 1 / 2 := B.le_sound hle1 Bmem_mid_of_rad_zero Bmem_half
    have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = u := ite_eq_left (hu_uh.trans huh_half)
    rw [hw_eq]
    exact ⟨hul_ok, huh_ok, hul_R, huh_R, hul0, hul_u, hu_uh, huh_half⟩

private theorem Bmem_mergeInit_right {acc : Bool × B} {nxt : B} {x : ℝ}
    (hnxt : Bmem nxt x) :
    (mergeInit acc nxt).1 = true ∧ Bmem (mergeInit acc nxt).2 x := by
  unfold mergeInit
  refine ⟨rfl, ?_⟩
  cases acc.1
  · exact hnxt
  · exact Bmem_hull_right' hnxt

private theorem Bmem_mergeInit_left {acc : Bool × B} {nxt : B} {x : ℝ}
    (h1 : acc.1 = true) (h2 : Bmem acc.2 x) :
    (mergeInit acc nxt).1 = true ∧ Bmem (mergeInit acc nxt).2 x := by
  unfold mergeInit
  rw [h1, bsel_true]
  exact ⟨rfl, Bmem_hull_left' h2⟩

private theorem Bmem_cond_mergeInit {g : Bool} {acc : Bool × B} {nxt : B} {x : ℝ}
    (h1 : acc.1 = true) (h2 : Bmem acc.2 x) :
    (bsel g (mergeInit acc nxt) acc).1 = true ∧ Bmem (bsel g (mergeInit acc nxt) acc).2 x := by
  cases g
  · exact ⟨h1, h2⟩
  · exact Bmem_mergeInit_left h1 h2

private theorem bor_true_left (b : Bool) : bor true b = true := rfl

private theorem le_ok_left_right {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true := by
  unfold B.le at h
  exact band_eq_true_iff.mp (band_eq_true_iff.mp h).1

private def sd2UpperEnclosure (wLo wHi : B) : B :=
  let pLo := (B.max wLo cA2).lower01
  let pHi := wHi.upper01
  let yLo := YValLeftTab pLo
  let yHi := bsel (B.exactEq pHi B.half) B.one (bsel (B.exactEq pLo pHi) yLo (YValLeftTab pHi))
  let twoPi := B.mul B.two B.fastPi
  B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))

private theorem sd2UpperEnclosure_sound {wLo wHi : B} {w : ℝ}
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0) (hwLo_w : wLo.mid ≤ w)
    (hw_wHi : w ≤ wHi.mid) (hwHi_half : wHi.mid ≤ 1 / 2) (hw_gt2 : a2_iso < w) :
    Bmem (sd2UpperEnclosure wLo wHi) (-(2 * Real.pi) / Y_ext w) := by
  obtain ⟨_, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA2_exact.2.1
  rw [cA2_exact.2.2] at hmax_mid
  have hmax_rad : (B.max wLo cA2).rad = 2 / 2 ^ 96 := by unfold B.rad; rw [hmax_R]; norm_num
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have ha2 : a2_iso = 1 / 4 := rfl
  have hmax_lo : a2_iso ≤ max wLo.mid a2_iso := le_max_right _ _
  have hmax_hi : max wLo.mid a2_iso ≤ w := max_le hwLo_w hw_gt2.le
  have hpLo_mid : (B.max wLo cA2).lower01.mid = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
    have hlb : (B.max wLo cA2).lbOf = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
      unfold B.lbOf; rw [hmax_mid, hmax_rad]
    rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith)
      (by rw [hlb]; linarith [hw_wHi, hwHi_half]), hlb]
  have hpHi_mid : wHi.upper01.mid = wHi.mid := by
    have hub : wHi.ubOf = wHi.mid := by unfold B.ubOf B.rad; rw [hwHi_R]; simp
    rw [upper01_mid_eq_ubOf (by rw [hub]; linarith [hw_gt2, hw_wHi])
      (by rw [hub]; linarith), hub]
  have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA2).lower01.mid := by rw [hpLo_mid]; linarith
  have hpLo_le_w : (B.max wLo cA2).lower01.mid ≤ w := by rw [hpLo_mid]; linarith
  have hw_le_pHi : w ≤ wHi.upper01.mid := by rw [hpHi_mid]; exact hw_wHi
  have hpHi_half : wHi.upper01.mid ≤ 1 / 2 := by rw [hpHi_mid]; exact hwHi_half
  have hyLo_mem : Bmem (YValLeftTab (B.max wLo cA2).lower01) (Y_ext (B.max wLo
    cA2).lower01.mid) :=
    YValLeftTab_ext_sound Bmem_mid_of_rad_zero
  have hyHi_mem : Bmem
      (bsel (B.exactEq wHi.upper01 B.half) B.one
        (bsel (B.exactEq (B.max wLo cA2).lower01 wHi.upper01)
          (YValLeftTab (B.max wLo cA2).lower01) (YValLeftTab wHi.upper01)))
      (Y_ext wHi.upper01.mid) := by
    cases heqH : B.exactEq wHi.upper01 B.half
    · rw [bsel_false]
      cases heqP : B.exactEq (B.max wLo cA2).lower01 wHi.upper01
      · rw [bsel_false]; exact YValLeftTab_ext_sound Bmem_mid_of_rad_zero
      · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]; exact
        hyLo_mem
    · rw [bsel_true, B.exactEq_sound heqH Bmem_mid_of_rad_zero Bmem_half]
      have h1 : Y_ext (1 / 2) = 1 := by unfold Y_ext; rw [e_ext_half]; norm_num
      rw [h1]; exact Bmem_one
  have hY_lo : Y_ext (B.max wLo cA2).lower01.mid ≤ Y_ext w :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
      ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
  have hY_hi : Y_ext w ≤ Y_ext wHi.upper01.mid :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
      ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
  have hYLo_pos : 0 < Y_ext (B.max wLo cA2).lower01.mid := by unfold Y_ext; positivity
  have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
  have htwoPi_mem : Bmem (B.mul B.two B.fastPi) (2 * Real.pi) :=
    Bmem_mul Bmem_two Bmem_fastPi
  dsimp [sd2UpperEnclosure]
  rw [neg_div]
  refine Bmem_hull (Bmem_neg (Bmem_div htwoPi_mem hyLo_mem))
    (Bmem_neg (Bmem_div htwoPi_mem hyHi_mem))
    ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
  · exact div_le_div_of_nonneg_left (by positivity) hYLo_pos hY_lo
  · exact div_le_div_of_nonneg_left (by positivity) hY_pos hY_hi

theorem SD2EnclTab_sound {uLoB uHiB : B} {uLo uHi u : ℝ}
    (hlo : Bmem uLoB uLo) (hhi : Bmem uHiB uHi)
    (hdom : 0 ≤ uLo ∧ uHi ≤ 1) (hu : uLo ≤ u ∧ u ≤ uHi) (hknot : ¬IsIsoKnot u) :
    Bmem (SD2EnclTab uLoB uHiB) (S_iso_deriv2 u) := by
  unfold SD2EnclTab
  dsimp only []
  intro hokAll
  obtain ⟨hhas3, hokRest⟩ := band_eq_true_iff.mp hokAll
  obtain ⟨hokOrd, hacc3_ok⟩ := band_eq_true_iff.mp hokRest
  have _ := hhas3
  obtain ⟨hul_ok_raw, huh_ok_raw⟩ := le_ok_left_right hokOrd
  have hul_ok_base : uLoB.ok = true := (lower01_ok uLoB).symm.trans hul_ok_raw
  have huh_ok_base : uHiB.ok = true := (upper01_ok uHiB).symm.trans huh_ok_raw
  obtain ⟨_, _, _, _, hul0, hul_le, _, _⟩ :=
    B.lower01_upper01_spec (hlo hul_ok_base) hdom.1 (hu.1.trans (hu.2.trans hdom.2))
  obtain ⟨_, _, _, _, _, _, huh_ge, huh1⟩ :=
    B.lower01_upper01_spec (hhi huh_ok_base) (hdom.1.trans (hu.1.trans hu.2)) hdom.2
  have hwPair := sd2_wPair_spec hul_ok_raw huh_ok_raw (lower01_R uLoB) (upper01_R uHiB) hul0
    (hul_le.trans hu.1) (hu.2.trans huh_ge) huh1
  generalize hwPair_def : bsel (B.le uHiB.upper01 B.half) (uLoB.lower01, uHiB.upper01)
      (bsel (B.le B.half uLoB.lower01)
        ((B.sub B.one uHiB.upper01).lower01, (B.sub B.one uLoB.lower01).upper01)
        ((B.min uLoB.lower01 (B.sub B.one uHiB.upper01).lower01).lower01, B.half)) = wp
    at hwPair hacc3_ok ⊢
  clear hwPair_def
  rcases wp with ⟨wLo, wHi⟩
  dsimp only [] at hwPair hacc3_ok ⊢
  obtain ⟨hwLo_ok, hwHi_ok, hwLo_R, hwHi_R, _, hwLo_w, hw_wHi, hwHi_half⟩ := hwPair
  let w : ℝ := if u ≤ 1 / 2 then u else 1 - u
  change wLo.mid ≤ w at hwLo_w
  change w ≤ wHi.mid at hw_wHi
  have hsd2_eq : S_iso_deriv2 u = S_iso_deriv2_left w := by
    unfold S_iso_deriv2; dsimp [w]; split_ifs <;> rfl
  rw [hsd2_eq]
  have hne1 : u ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : u ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : u ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : u ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  have hw_ne1 : w ≠ a1_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne1 heq
    · exact hne4 (by linarith)
  have hw_ne2 : w ≠ a2_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne2 heq
    · exact hne3 (by linarith)
  let acc0 : Bool × B := (false, ⟨0, 0, false⟩)
  let g1 := bor (B.lt wLo cA1) (band (B.exactEq wLo wHi) (B.exactEq wLo cA1))
  let acc1 := bsel g1 (mergeInit acc0 B.zero) acc0
  let g2 := bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
                (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2)))
  let nxt2 :=
    let pLo := (B.max wLo cA1).lower01
    let pHi := (B.min wHi cA2).upper01
    let yLo := YValLeftTab pLo
    let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeftTab pHi)
    let twoPiRho := B.mul (B.mul B.two B.fastPi) fastRhoIso
    B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))
  let acc2 := bsel g2 (mergeInit acc1 nxt2) acc1
  let g3 := bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2))
  let nxt3 := sd2UpperEnclosure wLo wHi
  let acc3 := bsel g3 (mergeInit acc2 nxt3) acc2
  change acc3.2.ok = true at hacc3_ok
  suffices hmem3 : Bmem acc3.2 (S_iso_deriv2_left w) by exact hmem3 hacc3_ok
  rcases lt_trichotomy w a1_iso with hw_lt1 | hw_eq1 | hw_gt1
  · have hval : S_iso_deriv2_left w = 0 := by unfold S_iso_deriv2_left; rw [ite_eq_left hw_lt1]
    rw [hval]
    have hlt1 : B.lt wLo cA1 = true :=
      lt_true_of_rad_zero hwLo_ok cA1_exact.1 hwLo_R cA1_exact.2.1
        (hwLo_w.trans_lt (hw_lt1.trans_eq cA1_exact.2.2.symm))
    have hg1 : g1 = true := by dsimp [g1]; rw [hlt1, bor_true_left]
    have hacc1 : acc1.1 = true ∧ Bmem acc1.2 0 := by
      dsimp [acc1]; rw [hg1, bsel_true]; exact Bmem_mergeInit_right Bmem_zero
    have hacc2 := Bmem_cond_mergeInit (g := g2) (nxt := nxt2) hacc1.1 hacc1.2
    exact (Bmem_cond_mergeInit (g := g3) (nxt := nxt3) hacc2.1 hacc2.2).2
  · exact absurd hw_eq1 hw_ne1
  · rcases lt_trichotomy w a2_iso with hw_lt2 | hw_eq2 | hw_gt2
    · have hval : S_iso_deriv2_left w = -(2 * Real.pi * rho_iso_real) / Y_ext w := by
        unfold S_iso_deriv2_left
        rw [ite_eq_right (not_lt.mpr hw_gt1.le), ite_eq_left hw_lt2,
          Y_iso_eq_Y_ext hw_gt1.le (by unfold a2_iso at hw_lt2; linarith)]
      rw [hval]
      have hlt_wLo_cA2 : B.lt wLo cA2 = true :=
        lt_true_of_rad_zero hwLo_ok cA2_exact.1 hwLo_R cA2_exact.2.1
          (hwLo_w.trans_lt (hw_lt2.trans_eq cA2_exact.2.2.symm))
      have hlt_cA1_wHi : B.lt cA1 wHi = true :=
        lt_true_of_rad_zero cA1_exact.1 hwHi_ok cA1_exact.2.1 hwHi_R
          ((cA1_exact.2.2.trans_lt hw_gt1).trans_le hw_wHi)
      have hg2 : g2 = true := by dsimp [g2]; rw [hlt_wLo_cA2, hlt_cA1_wHi]; rfl
      obtain ⟨_, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA1_exact.2.1
      rw [cA1_exact.2.2] at hmax_mid
      obtain ⟨_, hmin_R, hmin_mid⟩ := B_min_rad_zero hwHi_R cA2_exact.2.1
      rw [cA2_exact.2.2] at hmin_mid
      have hmax_rad : (B.max wLo cA1).rad = 2 / 2 ^ 96 := by unfold B.rad; rw [hmax_R]; norm_num
      have hmin_rad : (B.min wHi cA2).rad = 2 / 2 ^ 96 := by unfold B.rad; rw [hmin_R]; norm_num
      have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
      have ha1 : a1_iso = 1 / 256 := rfl
      have ha2 : a2_iso = 1 / 4 := rfl
      have hmax_lo : a1_iso ≤ max wLo.mid a1_iso := le_max_right _ _
      have hmax_hi : max wLo.mid a1_iso ≤ w := max_le hwLo_w hw_gt1.le
      have hmin_lo : w ≤ min wHi.mid a2_iso := le_min hw_wHi hw_lt2.le
      have hmin_hi : min wHi.mid a2_iso ≤ a2_iso := min_le_right _ _
      have hpLo_mid : (B.max wLo cA1).lower01.mid = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
        have hlb : (B.max wLo cA1).lbOf = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
          unfold B.lbOf; rw [hmax_mid, hmax_rad]
        rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith) (by rw [hlb]; linarith [hw_lt2]), hlb]
      have hpHi_mid : (B.min wHi cA2).upper01.mid = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
        have hub : (B.min wHi cA2).ubOf = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
          unfold B.ubOf; rw [hmin_mid, hmin_rad]
        rw [upper01_mid_eq_ubOf (by rw [hub]; linarith [hw_gt1]) (by rw [hub]; linarith), hub]
      have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA1).lower01.mid := by rw [hpLo_mid]; linarith
      have hpLo_le_w : (B.max wLo cA1).lower01.mid ≤ w := by rw [hpLo_mid]; linarith
      have hw_le_pHi : w ≤ (B.min wHi cA2).upper01.mid := by rw [hpHi_mid]; linarith
      have hpHi_half : (B.min wHi cA2).upper01.mid ≤ 1 / 2 := by rw [hpHi_mid]; linarith
      have hyLo_mem : Bmem (YValLeftTab (B.max wLo cA1).lower01) (Y_ext (B.max wLo
        cA1).lower01.mid) :=
        YValLeftTab_ext_sound Bmem_mid_of_rad_zero
      have hyHi_mem : Bmem (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
          (YValLeftTab (B.max wLo cA1).lower01) (YValLeftTab (B.min wHi cA2).upper01))
          (Y_ext (B.min wHi cA2).upper01.mid) := by
        cases heqP : B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01
        · rw [bsel_false]; exact YValLeftTab_ext_sound Bmem_mid_of_rad_zero
        · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]; exact
          hyLo_mem
      have hY_lo : Y_ext (B.max wLo cA1).lower01.mid ≤ Y_ext w :=
        Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
          ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
      have hY_hi : Y_ext w ≤ Y_ext (B.min wHi cA2).upper01.mid :=
        Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
          ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
      have hYLo_pos : 0 < Y_ext (B.max wLo cA1).lower01.mid := by unfold Y_ext; positivity
      have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
      have hnum_pos : 0 ≤ 2 * Real.pi * rho_iso_real := by have := rho_iso_gt_one_aux; positivity
      have htwoPiRho_mem : Bmem (B.mul (B.mul B.two B.fastPi) fastRhoIso) (2 * Real.pi *
        rho_iso_real) :=
        Bmem_mul (Bmem_mul Bmem_two Bmem_fastPi) Bmem_fastRhoIso
      have hnxt2_mem : Bmem nxt2 (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
        dsimp [nxt2]; rw [neg_div]
        refine Bmem_hull (Bmem_neg (Bmem_div htwoPiRho_mem hyLo_mem))
          (Bmem_neg (Bmem_div htwoPiRho_mem hyHi_mem))
          ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
        · exact div_le_div_of_nonneg_left hnum_pos hYLo_pos hY_lo
        · exact div_le_div_of_nonneg_left hnum_pos hY_pos hY_hi
      have hacc2 : acc2.1 = true ∧ Bmem acc2.2 (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
        dsimp [acc2]; rw [hg2, bsel_true]; exact Bmem_mergeInit_right hnxt2_mem
      exact (Bmem_cond_mergeInit (g := g3) (nxt := nxt3) hacc2.1 hacc2.2).2
    · exact absurd hw_eq2 hw_ne2
    · have hval : S_iso_deriv2_left w = -(2 * Real.pi) / Y_ext w := by
        unfold S_iso_deriv2_left
        have hw_ge1 : a1_iso < w := by unfold a1_iso a2_iso at *; linarith
        rw [ite_eq_right hw_ge1.not_gt, ite_eq_right (not_lt.mpr hw_gt2.le),
          Y_iso_eq_Y_ext hw_ge1.le (hw_wHi.trans hwHi_half)]
      rw [hval]
      have hlt_cA2_wHi : B.lt cA2 wHi = true :=
        lt_true_of_rad_zero cA2_exact.1 hwHi_ok cA2_exact.2.1 hwHi_R
          ((cA2_exact.2.2.trans_lt hw_gt2).trans_le hw_wHi)
      have hg3 : g3 = true := by dsimp [g3]; rw [hlt_cA2_wHi, bor_true_left]
      have hnxt3_mem : Bmem nxt3 (-(2 * Real.pi) / Y_ext w) :=
        sd2UpperEnclosure_sound hwLo_R hwHi_R hwLo_w hw_wHi hwHi_half hw_gt2
      dsimp [acc3]
      rw [hg3, bsel_true]
      exact (Bmem_mergeInit_right hnxt3_mem).2

end

end YuHalf.Profile
