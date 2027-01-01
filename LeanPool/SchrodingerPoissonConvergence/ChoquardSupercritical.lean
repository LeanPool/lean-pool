/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardRadialBounds

/-! # A finite-radius turning bound for large shooting amplitudes -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set MeasureTheory intervalIntegral
noncomputable section

namespace ChoquardRadialSegment

variable {R : ℝ} {u w p q : ℝ → ℝ}

private theorem integral_const_power (c r : ℝ) (n : ℕ) :
    ∫ s in 0..r, c * s ^ n = c * r ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  ring

theorem potential_lower_decreasing (H : ChoquardRadialSegment R u w p q)
    (hu : ∀ r ∈ Icc 0 R, 0 ≤ u r) (hanti : AntitoneOn u (Icc 0 R)) {r : ℝ}
    (hr : r ∈ Icc 0 R) : (u r) ^ 2 * r ^ 2 / 6 ≤ w r := by
  have hsub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2
  have hq (t : ℝ) (ht : t ∈ Icc 0 r) : (u r) ^ 2 * t ^ 3 / 3 ≤ q t := by
    have htR := hsub ht
    have htSub : Icc 0 t ⊆ Icc 0 R := Icc_subset_Icc_right htR.2
    have hc : Continuous (fun s : ℝ => (u r) ^ 2 * s ^ 2) :=
      continuous_const.mul (continuous_id.pow 2)
    have hU : ContinuousOn (fun s => s ^ 2 * (u s) ^ 2) (Icc 0 t) :=
      (continuous_id.pow 2).continuousOn.mul ((H.uContinuous.mono htSub).pow 2)
    have hpoly : (∫ s in 0..t, (u r) ^ 2 * s ^ 2) = (u r) ^ 2 * t ^ 3 / 3 := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num]
        using integral_const_power ((u r) ^ 2) t 2
    rw [H.potential_flux_integral htR, ← hpoly]
    apply integral_mono_on ht.1 (hc.intervalIntegrable 0 t) (hU.intervalIntegrable_of_Icc ht.1)
    intro s hs
    rw [mul_comm ((u r) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hu r hr) (hanti (htSub hs) hr (hs.2.trans ht.2)) 2) (sq_nonneg s)
  have hM : MonotoneOn (fun t => w t - (u r) ^ 2 * t ^ 2 / 6) (Icc 0 r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => q t / t ^ 2 - (u r) ^ 2 * t / 3)
      (convex_Icc _ _) ((H.wContinuous.mono hsub).sub
        ((((continuous_id.pow 2).const_mul ((u r) ^ 2)).div_const 6).continuousOn)) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by
        have hd := (hasDerivAt_id t).mul (hasDerivAt_id t)
        change HasDerivAt (fun z : ℝ => z * z) ((1 : ℝ) * t + t * 1) t at hd
        convert hd using 1
        · funext z; ring
        · ring
      have hd := (H.wRate t (Ioo_subset_Ioo_right hr.2 ht)).sub
        (((hpow.const_mul ((u r) ^ 2)).div_const 6))
      have heq : q t / t ^ 2 - (u r) ^ 2 * (2 * t) / 6 = q t / t ^ 2 - (u r) ^ 2 * t / 3 := by ring
      exact (heq ▸ hd).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (sq_pos_of_pos ht.1)).mpr
      convert hq t (Ioo_subset_Icc_self ht) using 1
      ring
  have h := hM ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
  change w 0 - (u r) ^ 2 * (0 : ℝ) ^ 2 / 6 ≤ w r - (u r) ^ 2 * r ^ 2 / 6 at h
  rw [H.wZero] at h
  linarith only [h]

/-- A sufficiently large central amplitude forces positive matter flux
    at the indicated radius if the shot stays nonnegative and decreasing
    up to there. The constant is a sufficient analytical bound. -/
theorem supercritical_positive_flux (H : ChoquardRadialSegment R u w p q)
    (ha : 500 ≤ u 0) (hR : Real.sqrt (6 / u 0) ≤ R)
    (hu : ∀ r ∈ Icc 0 R, 0 ≤ u r) (hanti : AntitoneOn u (Icc 0 R)) :
    0 < p (Real.sqrt (6 / u 0)) := by
  let A := u 0
  let T := Real.sqrt (6 / A)
  have hA : 0 < A := (by norm_num : (0 : ℝ) < 500).trans_le ha
  have hT : 0 < T := Real.sqrt_pos.2 (div_pos (by norm_num) hA)
  have hT₂ : T ^ 2 = 6 / A := Real.sq_sqrt (by positivity)
  have hTr : T ∈ Icc 0 R := ⟨hT.le, hR⟩
  have hsub : Icc 0 T ⊆ Icc 0 R := Icc_subset_Icc_right hR
  have hAmp (t : ℝ) (ht : t ∈ Icc 0 R) : 0 ≤ u t ∧ u t ≤ A :=
    ⟨hu t ht, hanti ⟨le_rfl, hT.le.trans hR⟩ ht ht.1⟩
  have hHalf (t : ℝ) (ht : t ∈ Icc 0 (T / 2)) : A / 2 ≤ u t := by
    have hTr' := hsub (Icc_subset_Icc_right (by linarith only [hT] : T / 2 ≤ T) ht)
    have hphi := H.signed_shooting_comparison 1 (by nlinarith only [ha]) hu hTr'
    have hw := (H.potential_upper A hAmp hTr').2.1
    have ht₂ := pow_le_pow_left₀ ht.1 ht.2 2
    have hwa : w t ≤ A / 2 := by
      calc
        _ ≤ A ^ 2 * t ^ 2 / 6 := hw
        _ ≤ A ^ 2 * (T / 2) ^ 2 / 6 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht₂ (sq_nonneg _)) (by norm_num)
        _ = A / 4 := by
          rw [div_pow, hT₂]
          field_simp [hA.ne']
          ring
        _ ≤ A / 2 := by linarith only [hA]
    dsimp only [A] at hwa ⊢
    linarith only [hphi, hwa]
  let F := fun t => t ^ 2 * w t * u t
  let G := fun t => t ^ 2 * u t
  have hFc : ContinuousOn F (Icc 0 T) :=
    ((continuous_id.pow 2).continuousOn.mul (H.wContinuous.mono hsub)).mul (H.uContinuous.mono hsub)
  have hGc : ContinuousOn G (Icc 0 T) :=
    (continuous_id.pow 2).continuousOn.mul (H.uContinuous.mono hsub)
  have hleft : A ^ 3 * (T / 2) ^ 5 / 240 ≤ ∫ t in 0..(T / 2), F t := by
    have hSub : Icc 0 (T / 2) ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith only [hT])
    have hPoly : Continuous (fun t : ℝ => (A ^ 3 / 48) * t ^ 4) := continuous_const.mul
      (continuous_id.pow 4)
    have heq : A ^ 3 * (T / 2) ^ 5 / 240 = ∫ t in 0..(T / 2), (A ^ 3 / 48) * t ^ 4 := by
      rw [integral_const_power]
      ring
    rw [heq]
    apply integral_mono_on (by linarith only [hT]) (hPoly.intervalIntegrable 0 (T / 2))
      ((hFc.mono hSub).intervalIntegrable_of_Icc (by linarith only [hT]))
    intro t ht
    have htR := hsub (hSub ht)
    have hU := hHalf t ht
    have hW : A ^ 2 * t ^ 2 / 24 ≤ w t := by
      refine le_trans ?_ (H.potential_lower_decreasing hu hanti htR)
      have hpow := pow_le_pow_left₀ (show 0 ≤ A / 2 by positivity) hU 2
      have hp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (sq_nonneg t))
        (show 0 ≤ (6 : ℝ) by norm_num)
      convert hp using 1
      ring
    change (A ^ 3 / 48) * t ^ 4 ≤ t ^ 2 * w t * u t
    calc
      _ = t ^ 2 * (A ^ 2 * t ^ 2 / 24) * (A / 2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hW (sq_nonneg t)) hU (by positivity)
        (mul_nonneg (sq_nonneg _) ((by positivity : 0 ≤ A ^ 2 * t ^ 2 / 24).trans hW))
  have hFull : A ^ 3 * (T / 2) ^ 5 / 240 ≤ ∫ t in 0..T, F t := by
    have hmid : T / 2 ≤ T := by linarith only [hT]
    have hLT : 0 ≤ T / 2 := by positivity
    have hadd := integral_add_adjacent_intervals (μ := volume)
      ((hFc.mono (Icc_subset_Icc_right hmid)).intervalIntegrable_of_Icc hLT)
      ((hFc.mono (Icc_subset_Icc_left hLT)).intervalIntegrable_of_Icc hmid)
    rw [← hadd]
    refine hleft.trans (le_add_of_nonneg_right ?_)
    refine integral_nonneg hmid (fun t ht => ?_)
    have htR : t ∈ Icc 0 R := ⟨hLT.trans ht.1, ht.2.trans hR⟩
    exact mul_nonneg (mul_nonneg (sq_nonneg t) (H.potential_upper A hAmp htR).1) (hu t htR)
  have hG : (∫ t in 0..T, G t) ≤ A * T ^ 3 / 3 := by
    have hPoly : Continuous (fun t : ℝ => A * t ^ 2) := continuous_const.mul (continuous_id.pow 2)
    have hpoly : (∫ s in 0..T, A * s ^ 2) = A * T ^ 3 / 3 := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num]
        using integral_const_power A T 2
    rw [← hpoly]
    apply integral_mono_on hT.le (hGc.intervalIntegrable_of_Icc hT.le) (hPoly.intervalIntegrable 0
      T)
    intro t ht
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (hAmp t (hsub ht)).2 (sq_nonneg _)
  have hFlux : p T = (∫ t in 0..T, F t) - (∫ t in 0..T, G t) := by
    rw [H.matter_flux_integral hTr, ← integral_sub
      (hFc.intervalIntegrable_of_Icc hT.le) (hGc.intervalIntegrable_of_Icc hT.le)]
    congr 1
    funext t
    dsimp only [F, G]
    ring
  have hstrict : 0 < A ^ 3 * (T / 2) ^ 5 / 240 - A * T ^ 3 / 3 := by
    rw [show A ^ 3 * (T / 2) ^ 5 / 240 = A ^ 3 * T ^ 2 * T ^ 3 / 7680 by ring, hT₂]
    have heq : A ^ 3 * (6 / A) * T ^ 3 / 7680 - A * T ^ 3 / 3 = A * T ^ 3 * (3 * A - 1280) / 3840
      := by
      field_simp [hA.ne']
      ring
    rw [heq]
    have hf : 0 < 3 * A - 1280 := by linarith only [show 500 ≤ A from ha]
    positivity
  change 0 < p T
  rw [hFlux]
  exact hstrict.trans_le (sub_le_sub hFull hG)

end ChoquardRadialSegment
end
end C19SchrodingerPoisson
