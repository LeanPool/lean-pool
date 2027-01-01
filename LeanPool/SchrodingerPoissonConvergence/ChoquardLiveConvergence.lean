/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardWeightedProfile
public import LeanPool.SchrodingerPoissonConvergence.StandingReferenceBudgets
public import LeanPool.SchrodingerPoissonConvergence.ChargeFeedback
public import LeanPool.SchrodingerPoissonConvergence.StandingDemodulatedTracking

/-! # Nonvanishing standing Schrödinger–Poisson convergence from v40.5 -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Filter C19Core.CoarseGraining Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Uniform convergence to one nonzero standing Schrödinger–Poisson profile
    on each fixed slow-time interval. The two native fields evolve from the
    prepared pair, at every site and for all compatible small time steps. -/
theorem choquard_live_slow_time_convergence :
    ∃ a > 0, ∃ t₀ : ℝ, ∃ L > 1, ∃ profileBound ≥ 0,
      StandingWeightedProfile (choquardMatterProfile a t₀) (choquardRegulatorProfile a t₀ L)
        (choquardFrequency L) profileBound ∧
      ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ T : ℝ, 0 ≤ T →
        ∃ C > 0, ∃ eta > 0,
          ∀ t h : ℝ, 0 < t → t ≤ eta → 0 < h → h ≤ 1 / 32 → h ≤ t ^ 2 →
          let m := b * t
          let freq := choquardFrequency L
          let p := matter (m ^ 4) (realSample (m ^ 2) (choquardMatterProfile a t₀))
          let c := regulator (m ^ 4) (fun i => choquardRegulatorProfile a t₀ L (samplePoint (m ^
            2) i))
          let w := standingRoot h (361 + 38 * m ^ 4 * freq)
          let live := standingLive h w p c
          let ref := standingReference w p c
          let phaseFreq := b ^ 4 * freq
          let phaseDefect := T * (‖standingPhaseSlope phaseFreq (h,
            t ^ 4) - (-I * (phaseFreq : ℂ))‖ +
            h * t ^ 4 * phaseFreq ^ 2)
          ‖p 0‖ / t ^ 4 = (6 * Real.sqrt 2 / 19) * b ^ 4 * a ∧
          ∀ n : ℕ, (n : ℝ) * (h * t ^ 4) ≤ T → ∀ i,
            ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ C * t ∧
            ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ C * t ∧
            ‖((star (carrierStep h)) ^ n * (live n).1 i -
              Complex.exp (-I * (↑(phaseFreq * ((n : ℝ) * (h * t ^ 4))) : ℂ)) * p i) / (t : ℂ) ^
                4‖ ≤
                C * t + phaseDefect := by
  obtain ⟨a, ha, t₀, L, hL, X, hX, H, hCenter⟩ := choquard_weighted_standing_profile
  let F := choquardMatterProfile a t₀
  let V := choquardRegulatorProfile a t₀ L
  let freq := choquardFrequency L
  obtain ⟨b, hb, hb₁, D, hD, hPrep⟩ := weighted_standing_reference_ready F V freq X hX H
  let A := 1 + 76 * |freq|
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hf : freq ≤ 0 := by dsimp only [freq, choquardFrequency]; nlinarith only [hL]
  let K := 1 + D + A ^ 2
  have hK : 0 < K := by positivity
  have hKD : D ≤ K := by dsimp only [K]; linarith only [sq_nonneg A]
  have hKA : A ^ 2 / 2 ≤ K := by dsimp only [K]; linarith only [sq_nonneg A, hD]
  refine ⟨a, ha, t₀, L, hL, X, hX, H, b, hb, hb₁, fun T _ => ?_⟩
  let gain := Real.exp (standingWorkRate A * T)
  let q := K * gain
  have hq : 0 < q := mul_pos hK (Real.exp_pos _)
  let eta := min 1 (min (1 / (1+|freq|)) (1 / (2000000 * q)))
  have hEta : 0 < eta := lt_min (by norm_num)
    (lt_min (by positivity) (by positivity))
  refine ⟨15 * q, by positivity, eta, hEta, fun t h ht htEta hh hh₁ hht => ?_⟩
  let m := b * t
  let p := matter (m ^ 4) (realSample (m ^ 2) F)
  let c := regulator (m ^ 4) (fun i => V (samplePoint (m ^ 2) i))
  let k := 361 + 38 * m ^ 4 * freq
  let w := standingRoot h k
  have ht₁ : t ≤ 1 := htEta.trans (min_le_left _ _)
  have hm : 0 < m := mul_pos hb ht
  have hmt : m ≤ t := mul_le_of_le_one_left ht.le hb₁
  have hm₁ := hmt.trans ht₁
  have htFreq : t * (1+|freq|) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (htEta.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmf : m ^ 4 * |freq| ≤ 1 := by
    have hmPow : m ^ 4 ≤ m := by
      simpa only [pow_one] using pow_le_pow_of_le_one hm.le hm₁ (by decide : 1 ≤ 4)
    have hm' := mul_le_mul_of_nonneg_right (hmPow.trans hmt) (abs_nonneg freq)
    linarith only [hm', htFreq, ht.le]
  have hk₀ : 0 ≤ k := by
    rw [abs_of_nonpos hf] at hmf
    dsimp only [k]
    linarith
  have hk₁ : k ≤ 361 := by
    dsimp only [k]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hm.le 4) hf]
  have hh₂ : h ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hh.le hh₁ 2
  have hRoot : 0 ≤ centeredPhaseRateSq h k := by
    unfold centeredPhaseRateSq
    have h := mul_le_mul hh₂ hk₁ hk₀ (sq_nonneg (1 / 32 : ℝ))
    exact mul_nonneg hk₀ (by nlinarith only [h])
  have hCarrier : 0 ≤ centeredPhaseRateSq h 361 := by
    unfold centeredPhaseRateSq
    nlinarith only [hh₂]
  have hre : 1 / 2 ≤ (carrierStep h).re := by
    change 1 / 2 ≤ 1 - h ^ 2 * 361 / 2
    nlinarith only [hh₂]
  have him : 4 * h ≤ |(carrierStep h).im| :=
    (show 4 * h ≤ 15 * h by linarith only [hh.le]).trans
      (canonical_carrier_im_lower h hh (hh₁.trans (by norm_num)))
  have hPhase : ‖w - carrierStep h‖ ≤ h * t ^ 4 * A := by
    have hBound := standing_slow_root_bound h m freq hh hh₁ hk₀ hf
    refine hBound.trans ?_
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmt 4)
      (show 0 ≤ 76 * |freq| * h by positivity)
    nlinarith only [h', mul_nonneg hh.le (pow_nonneg ht.le 4)]
  have htGain : t ≤ 1 / (2000000 * q) := htEta.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSmall : K * t ^ 5 * Real.exp (standingWorkRate A * T) ≤ t ^ 4 / 2000000 := by
    have hhq := (le_div_iff₀ (show 0 < 2000000 * q by positivity)).mp htGain
    have h := mul_le_mul_of_nonneg_right (show q * t ≤ 1 / 2000000 by linarith only [hhq])
      (pow_nonneg ht.le 4)
    change K * t ^ 5 * gain ≤ _
    have he : K * t ^ 5 * gain = (q * t) * t ^ 4 := by dsimp only [q]; ring
    rw [he]
    linarith only [h]
  obtain ⟨hp₃, hp₂, hcPt, hpFar, hcFar, hRef⟩ := hPrep t h ht ht₁ hh.ne'
  have hOrigin : samplePoint (m ^ 2) (0 : CubicSite) = 0 := by
    funext j
    simp [samplePoint]
  have hP0 : ‖p 0‖ / t ^ 4 = (6 * Real.sqrt 2 / 19) * b ^ 4 * a := by
    have h : p 0 = (((m ^ 4) * (6 * Real.sqrt 2 / 19) * a : ℝ) : ℂ) := by
      simp only [p, matter, realSample, hOrigin, F, hCenter, Complex.ofReal_mul]
      ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    dsimp only [m]
    rw [mul_pow]
    field_simp [ht.ne']
  refine ⟨hP0, fun n hn i => ?_⟩
  have hOut := standing_live_scaled_rate h t (carrierStep h) w (carrierFrequency h)
    (carrier_exact h hCarrier) (standing_root_laws h k hRoot).1 hh hh₁ ht ht₁ hht hre him
    p c n hK (mul_le_mul_of_nonneg_right hKD (pow_nonneg ht.le 9))
    hA hKA hn hSmall hp₃ hp₂ hcPt hpFar hcFar hPhase (fun i _ => hRef hRoot i)
    n (Nat.le_succ n) i
  let live := standingLive h w p c
  let ref := standingReference w p c
  have hErr : ‖((live n).1 i - (ref n).1 i) / (t : ℂ) ^ 4‖ ≤ 15 * q * t ∧
      ‖((live n).2 i - (ref n).2 i) / (t : ℂ) ^ 4‖ ≤ 15 * q * t := by
    simpa only [live, ref, q, mul_assoc, gain] using hOut
  refine ⟨hErr.1, hErr.2, ?_⟩
  let phaseFreq := b ^ 4 * freq
  have heq : 361 + 38 * t ^ 4 * phaseFreq = k := by dsimp only [phaseFreq, k, m]; ring
  have hAbs : |phaseFreq| = b ^ 4 * |freq| := by
    dsimp only [phaseFreq]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hb.le _)]
  have hPhaseSmall : h * t ^ 4 * |phaseFreq| ≤ 1 := by
    rw [hAbs]
    have hh' : h ≤ 1 := hh₁.trans (by norm_num)
    have hBound := mul_le_of_le_one_left (mul_nonneg (pow_nonneg hm.le 4) (abs_nonneg freq)) hh'
    calc
      _ = h * (m ^ 4 * |freq|) := by dsimp only [m]; ring
      _ ≤ m ^ 4 * |freq| := hBound
      _ ≤ 1 := hmf
  have hPhaseError := standing_exact_phase_error h (t ^ 4) phaseFreq T hh hh₁
    (pow_pos ht 4) hPhaseSmall hCarrier (heq.symm ▸ hRoot) n hn
  dsimp only at hPhaseError
  rw [heq] at hPhaseError
  have hw : ‖w‖ = 1 := (standing_root_laws h k hRoot).1
  have hPoint := (hRef hRoot 0).matterPointwise i
  change ‖w ^ 1 * p i‖ ≤ (t ^ 2) ^ 2 at hPoint
  rw [norm_mul, norm_pow, hw, one_pow, one_mul, ← pow_mul] at hPoint
  have hpScaled : ‖p i / ((t ^ 4 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos ht _)]
    exact (div_le_one₀ (pow_pos ht _)).mpr hPoint
  have hErrP := hErr.1
  change ‖((live n).1 i - w ^ n * p i) / (t : ℂ) ^ 4‖ ≤ 15 * q * t at hErrP
  have hOutPhase := standing_demodulated_tracking (carrierStep h) w ((live n).1 i) (p i)
    (Complex.exp (-I * (↑(phaseFreq * ((n : ℝ) * (h * t ^ 4))) : ℂ))) (t ^ 4)
    (15 * q * t) (T * (‖standingPhaseSlope phaseFreq (h, t ^ 4) - (-I * (phaseFreq : ℂ))‖ +
      h * t ^ 4 * phaseFreq ^ 2)) n (pow_ne_zero _ ht.ne') (carrier_exact h hCarrier).unit hpScaled
    (by simpa only [ofReal_pow] using hErrP) hPhaseError
  simpa only [ofReal_pow, live, phaseFreq] using hOutPhase

end
end C19SchrodingerPoisson
