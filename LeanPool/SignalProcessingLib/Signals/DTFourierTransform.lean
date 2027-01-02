/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierSeries
public import LeanPool.SignalProcessingLib.Systems.FrequencyResponse
public import LeanPool.SignalProcessingLib.Signals.OneSided
public import LeanPool.SignalProcessingLib.Signals.DiscreteImpulse

/-!
# The Discrete-Time Fourier Transform (Oppenheim §§ 5.1–5.2, Table 5.2)

This module defines the discrete-time Fourier transform (DTFT) `dtFourierTransform`
for complex discrete-time signals and its inverse synthesis integral `dtFourierInv`.
By viewing `X(e^{jΩ})` as a `2π`-periodic function on `ℝ`, the core regularity,
inversion, and Parseval energy results follow directly from `CTFourierSeries`
at period `T = 2π`, alongside worked transform pairs from Oppenheim Table 5.2.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace SignalProcessingLib

/-! ## Definitions and Bridges to Frequency Response and CTFS -/

/-- Discrete-time Fourier transform (analysis equation, Oppenheim eq. 5.9):
`X(e^{jΩ}) = ∑' n : ℤ, x[n] e^{-j Ω n}`. -/
noncomputable def dtFourierTransform (x : DTSignal ℂ) (Ω : ℝ) : ℂ :=
  ∑' n : ℤ, x n * star (dtTone Ω n)

/-- Inverse discrete-time Fourier transform (synthesis equation, eq. 5.8):
`x[n] = (1 / 2π) ∫₀^{2π} X(e^{jΩ}) e^{j Ω n} dΩ`. -/
noncomputable def dtFourierInv (X : CTSignal ℂ) (n : ℤ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ Ω in (0 : ℝ)..(2 * Real.pi), X Ω * dtTone Ω n

/-- Two-sided geometric sequence `r^{|n|}` (Oppenheim Example 5.2). -/
noncomputable def dtSymmetricGeometric (r : ℝ) : DTSignal ℂ :=
  fun n => ((r ^ n.natAbs : ℝ) : ℂ)

/-- Symmetric discrete-time rectangular pulse `1_{|n| ≤ N₁}` (Example 5.3). -/
def dtRectPulse (N₁ : ℕ) : DTSignal ℂ :=
  fun n => if n.natAbs ≤ N₁ then 1 else 0

/-- Discrete-time ideal lowpass filter impulse response (Example 5.4):
`h[n] = sin(W n) / (π n)` with `h[0] = W / π`. -/
noncomputable def dtIdealLowpass (W : ℝ) : DTSignal ℂ :=
  fun n =>
    if n = 0 then ((W / Real.pi : ℝ) : ℂ)
    else Complex.sin ((W * (n : ℝ) : ℝ)) / ((Real.pi * (n : ℝ) : ℝ) : ℂ)

/-- `2π`-periodic ideal lowpass frequency response equal to `1` on `|Ω| < W`. -/
noncomputable def dtIdealLowpassSpectrum (W : ℝ) : CTSignal ℂ :=
  ctSquareWave (2 * Real.pi) W

/-- `dtFourierTransform` coincides with `dtFreqResponse`. -/
theorem dtFourierTransform_eq_dtFreqResponse : dtFourierTransform = dtFreqResponse := by
  ext x Ω
  rfl

/-- Every discrete-time Fourier transform is `2π`-periodic in `Ω`. -/
theorem dtFourierTransform_periodic (x : DTSignal ℂ) :
    Function.Periodic (dtFourierTransform x) (2 * Real.pi) :=
  dtFreqResponse_periodic x

/-- Norm bound `‖X(e^{jΩ})‖ ≤ ∑' n, ‖x[n]‖` for `ℓ¹` sequences. -/
theorem dtFourierTransform_norm_le {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖))
    (Ω : ℝ) :
    ‖dtFourierTransform x Ω‖ ≤ ∑' n : ℤ, ‖x n‖ :=
  dtFreqResponse_norm_le hx Ω

/-- Fundamental angular frequency of a `2π`-periodic spectrum equals `1`. -/
@[simp] lemma ctFundamentalFreq_two_pi : ctFundamentalFreq (2 * Real.pi) = 1 := by
  unfold ctFundamentalFreq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Inverse DTFT at index `n` equals the `(-n)`-th `2π`-periodic CTFS
coefficient of `X`. -/
theorem dtFourierInv_eq_ctFourierCoeff (X : CTSignal ℂ) (n : ℤ) :
    dtFourierInv X n = ctFourierCoeff (2 * Real.pi) X (-n) := by
  unfold dtFourierInv ctFourierCoeff
  refine congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    (intervalIntegral.integral_congr fun Ω _ => congrArg (X Ω * ·) ?_)
  rw [ctFundamentalFreq_two_pi, mul_one, conj_ctTone, Int.cast_neg, neg_neg]
  simp only [dtTone, ctTone]
  congr 1; push_cast; ring

/-- For any `2π`-periodic spectrum, the inverse DTFT integral over `[0, 2π]`
equals the symmetric integral over `[-π, π]` (Oppenheim eq. 5.8). -/
theorem dtFourierInv_eq_integral_centered {X : CTSignal ℂ}
    (hper : Function.Periodic X (2 * Real.pi)) (n : ℤ) :
    dtFourierInv X n =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ Ω in (-Real.pi)..Real.pi, X Ω * dtTone Ω n := by
  rw [dtFourierInv_eq_ctFourierCoeff,
    ctFourierCoeff_eq_integral_centered (mul_ne_zero two_ne_zero Real.pi_ne_zero) hper (-n)]
  have hneg : -(2 * Real.pi) / 2 = -Real.pi := by ring
  have hpos : 2 * Real.pi / 2 = Real.pi := by ring
  rw [hneg, hpos]
  refine congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    (intervalIntegral.integral_congr fun Ω _ => congrArg (X Ω * ·) ?_)
  rw [ctFundamentalFreq_two_pi, mul_one, conj_ctTone, Int.cast_neg, neg_neg]
  simp only [dtTone, ctTone]
  congr 1; push_cast; ring

/-! ## Regularity, Inversion, Uniqueness, and Parseval (§§ 5.1–5.2, 5.6) -/

/-- `dtFourierTransform x` admits an absolutely convergent `2π`-periodic Fourier
series with coefficients `k ↦ x (-k)`. -/
theorem hasCTFourierSeries_dtFourierTransform {x : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) :
    HasCTFourierSeries (2 * Real.pi) (dtFourierTransform x) (fun k => x (-k)) := by
  intro Ω
  have hnorm : Summable (fun n : ℤ => ‖x n * star (dtTone Ω n)‖) := by
    refine hx.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_mul, norm_star, dtTone_norm, mul_one]
  have hsum : HasSum (fun n : ℤ => x n * star (dtTone Ω n)) (dtFourierTransform x Ω) :=
    hnorm.of_norm.hasSum
  have hequiv := (Equiv.neg ℤ).hasSum_iff.mpr hsum
  refine hequiv.congr_fun fun k => ?_
  dsimp only [Function.comp_def, Equiv.neg_apply]
  congr 1
  rw [ctFundamentalFreq_two_pi, mul_one, Equiv.neg_apply, dtTone, conj_ctTone]
  simp only [ctTone]
  congr 1; push_cast; ring

/-- Continuity of the DTFT for any `ℓ¹` discrete-time sequence. -/
theorem dtFourierTransform_continuous {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖)) :
    Continuous (dtFourierTransform x) := by
  have ha : Summable (fun k : ℤ => ‖x (-k)‖) := (Equiv.neg ℤ).summable_iff.mpr hx
  exact continuous_of_hasCTFourierSeries ha (hasCTFourierSeries_dtFourierTransform hx)

/-- DTFT inversion theorem (Oppenheim eqs. 5.8–5.9) for `ℓ¹` sequences:
`dtFourierInv (dtFourierTransform x) n = x n`. -/
theorem dtFourierInv_dtFourierTransform {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖))
    (n : ℤ) :
    dtFourierInv (dtFourierTransform x) n = x n := by
  have ha : Summable (fun k : ℤ => ‖x (-k)‖) := (Equiv.neg ℤ).summable_iff.mpr hx
  have htwo : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [dtFourierInv_eq_ctFourierCoeff]
  simpa using ctFourierCoeff_of_summable htwo ha (hasCTFourierSeries_dtFourierTransform hx) (-n)

/-- Injectivity of `dtFourierTransform` on `ℓ¹` discrete-time signals. -/
theorem dtFourierTransform_injective {x y : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖))
    (heq : dtFourierTransform x = dtFourierTransform y) :
    x = y := by
  ext n
  rw [← dtFourierInv_dtFourierTransform hx n, ← dtFourierInv_dtFourierTransform hy n, heq]

/-- Parseval's theorem for the discrete-time Fourier transform (Oppenheim § 5.6):
`∑' n, ‖x[n]‖² = (1 / 2π) ∫₀^{2π} ‖X(e^{jΩ})‖² dΩ`. -/
theorem dtFourierTransform_parseval {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖)) :
    (∑' n : ℤ, ‖x n‖ ^ 2) =
      (1 / (2 * Real.pi)) * ∫ Ω in (0 : ℝ)..(2 * Real.pi), ‖dtFourierTransform x Ω‖ ^ 2 := by
  have ha : Summable (fun k : ℤ => ‖x (-k)‖) := (Equiv.neg ℤ).summable_iff.mpr hx
  have htwo : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hp := ctFourier_parseval_of_summable htwo ha (hasCTFourierSeries_dtFourierTransform hx)
  have htsum : (∑' k : ℤ, ‖x (-k)‖ ^ 2) = ∑' n : ℤ, ‖x n‖ ^ 2 :=
    (Equiv.neg ℤ).tsum_eq (fun n => ‖x n‖ ^ 2)
  rw [htsum] at hp
  rw [← hp, ctPeriodEnergy, div_eq_mul_inv, one_div, mul_comm]

/-- Total discrete-time energy expressed via Parseval's DTFT spectral integral. -/
theorem dtEnergy_of_dtFourierTransform {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖)) :
    HasDTEnergy x
      ((1 / (2 * Real.pi)) * ∫ Ω in (0 : ℝ)..(2 * Real.pi), ‖dtFourierTransform x Ω‖ ^ 2) := by
  have hsq : Summable (fun n : ℤ => ‖x n‖ ^ 2) := by
    refine Summable.of_norm_bounded (g := fun n => (∑' m : ℤ, ‖x m‖) * ‖x n‖) (hx.mul_left _) ?_
    intro n
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hx.le_tsum n fun _ _ => norm_nonneg _) (norm_nonneg _)
  rw [← dtFourierTransform_parseval hx]
  exact hsq.hasSum

/-! ## Worked Transform Pairs (Oppenheim Examples 5.1–5.4, Table 5.2) -/

/-- Unit impulse DTFT pair: `δ[n] ↔ 1`. -/
theorem dtFourierTransform_dtImpulse (Ω : ℝ) :
    dtFourierTransform (fun n => (dtImpulse n : ℂ)) Ω = 1 := by
  unfold dtFourierTransform
  rw [tsum_eq_single (0 : ℤ)]
  · simp [dtImpulse, dtTone, ctTone]
  · intro n hn
    simp [dtImpulse, hn]

/-- Shifted unit impulse DTFT pair: `δ[n - n₀] ↔ e^{-j Ω n₀}`. -/
theorem dtFourierTransform_shifted_dtImpulse (n₀ : ℤ) (Ω : ℝ) :
    dtFourierTransform (fun n => (shift n₀ dtImpulse n : ℂ)) Ω = dtTone (-Ω) n₀ := by
  unfold dtFourierTransform
  rw [tsum_eq_single n₀]
  · simp [shift, dtImpulse, dtTone, conj_ctTone]
  · intro n hn
    have hsub : n - n₀ ≠ 0 := sub_ne_zero.mpr hn
    simp [shift, dtImpulse, hsub]

/-- Causal geometric sequence DTFT pair (`|r| < 1`, Example 5.1):
`rⁿ u[n] ↔ 1 / (1 - r e^{-jΩ})`. -/
theorem dtFourierTransform_rightGeometric {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    dtFourierTransform (fun n => (rightGeometric r n : ℂ)) Ω =
      1 / (1 - (r : ℂ) * dtTone (-Ω) 1) :=
  dtFreqResponse_firstOrder hr Ω

/-- Two-sided geometric sequence DTFT pair (`|r| < 1`, Example 5.2):
`r^{|n|} ↔ (1 - r²) / (1 - 2 r cos Ω + r²)`. -/
theorem dtFourierTransform_symmetricGeometric {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    dtFourierTransform (dtSymmetricGeometric r) Ω =
      ((1 - r ^ 2 : ℝ) : ℂ) / ((1 - 2 * r * Real.cos Ω + r ^ 2 : ℝ) : ℂ) := by
  have hpos_sum : Summable (fun n : ℤ => (rightGeometric r n : ℂ) * star (dtTone Ω n)) := by
    refine Summable.of_norm_bounded (g := fun n => ‖(rightGeometric r n : ℂ)‖) ?_ ?_
    · have hs := (summable_rightGeometric_iff r).mpr hr
      simpa using hs
    · intro n
      rw [norm_mul, norm_star, dtTone_norm, mul_one]
  have hneg_sum : Summable (fun n : ℤ => (rightGeometric r (-n) : ℂ) * star (dtTone Ω n)) := by
    refine Summable.of_norm_bounded (g := fun n => ‖(rightGeometric r (-n) : ℂ)‖) ?_ ?_
    · have hs := (summable_rightGeometric_iff r).mpr hr
      exact ((Equiv.neg ℤ).summable_iff.mpr hs).congr fun n => by simp
    · intro n
      rw [norm_mul, norm_star, dtTone_norm, mul_one]
  have himp_sum : Summable (fun n : ℤ => (dtImpulse n : ℂ) * star (dtTone Ω n)) :=
    (summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn => by
      simp only [Finset.mem_singleton] at hn
      simp [dtImpulse, hn])
  have hsplit : (fun n : ℤ => dtSymmetricGeometric r n * star (dtTone Ω n)) =
      fun n => (rightGeometric r n : ℂ) * star (dtTone Ω n) +
        (rightGeometric r (-n) : ℂ) * star (dtTone Ω n) -
        (dtImpulse n : ℂ) * star (dtTone Ω n) := by
    ext n
    rw [← add_mul, ← sub_mul]
    congr 1
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h1 : ¬ 0 ≤ n := not_le.mpr hn
      have h2 : 0 ≤ -n := by omega
      have hn0 : n ≠ 0 := hn.ne
      have habs : (-n).toNat = n.natAbs := by omega
      rw [dtSymmetricGeometric, rightGeometric, rightGeometric, dtImpulse,
        ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_left_iff.mpr (fun h => absurd h2 h),
        ite_eq_right_iff.mpr (fun h => absurd h hn0), habs]
      push_cast
      ring
    · simp [dtSymmetricGeometric, rightGeometric, dtImpulse]
    · have h1 : 0 ≤ n := hn.le
      have h2 : ¬ 0 ≤ -n := by omega
      have hn0 : n ≠ 0 := hn.ne'
      have habs : n.toNat = n.natAbs := by omega
      rw [dtSymmetricGeometric, rightGeometric, rightGeometric, dtImpulse,
        ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_right_iff.mpr (fun h => absurd h h2),
        ite_eq_right_iff.mpr (fun h => absurd h hn0), habs]
      push_cast
      ring
  have hpos_val : (∑' n : ℤ, (rightGeometric r n : ℂ) * star (dtTone Ω n)) =
      1 / (1 - (r : ℂ) * dtTone (-Ω) 1) :=
    dtFourierTransform_rightGeometric hr Ω
  have hneg_val : (∑' n : ℤ, (rightGeometric r (-n) : ℂ) * star (dtTone Ω n)) =
      1 / (1 - (r : ℂ) * dtTone Ω 1) := by
    have hidx : (∑' n : ℤ, (rightGeometric r (-n) : ℂ) * star (dtTone Ω n)) =
        ∑' m : ℤ, (rightGeometric r m : ℂ) * star (dtTone (-Ω) m) := by
      have heq : (fun n : ℤ => (rightGeometric r (-n) : ℂ) * star (dtTone Ω n)) =
          fun n => (fun m : ℤ => (rightGeometric r m : ℂ) * star (dtTone (-Ω) m)) (-n) := by
        ext n
        dsimp only
        congr 1
        rw [dtTone, conj_ctTone, dtTone, conj_ctTone]
        simp only [ctTone]
        congr 1; push_cast; ring
      rw [heq]
      exact (Equiv.neg ℤ).tsum_eq (fun m => (rightGeometric r m : ℂ) * star (dtTone (-Ω) m))
    have h_rf := dtFourierTransform_rightGeometric hr (-Ω)
    unfold dtFourierTransform at h_rf
    rw [hidx, h_rf, neg_neg]
  have himp_val : (∑' n : ℤ, (dtImpulse n : ℂ) * star (dtTone Ω n)) = 1 :=
    dtFourierTransform_dtImpulse Ω
  unfold dtFourierTransform
  rw [hsplit, (hpos_sum.add hneg_sum).tsum_sub himp_sum, hpos_sum.tsum_add hneg_sum,
    hpos_val, hneg_val, himp_val]
  have hz1 : 1 - (r : ℂ) * dtTone (-Ω) 1 ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = (r : ℂ) * dtTone (-Ω) 1 := sub_eq_zero.mp h0
    have hn : ‖(1 : ℂ)‖ = ‖(r : ℂ) * dtTone (-Ω) 1‖ := congrArg norm h1
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, dtTone_norm, mul_one] at hn
    linarith
  have hz2 : 1 - (r : ℂ) * dtTone Ω 1 ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = (r : ℂ) * dtTone Ω 1 := sub_eq_zero.mp h0
    have hn : ‖(1 : ℂ)‖ = ‖(r : ℂ) * dtTone Ω 1‖ := congrArg norm h1
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, dtTone_norm, mul_one] at hn
    linarith
  have hcos : dtTone Ω 1 + dtTone (-Ω) 1 = (2 : ℂ) * (Real.cos Ω : ℂ) := by
    have hc : ((Real.cos Ω : ℝ) : ℂ) = Complex.cos (Ω : ℂ) := by simp
    rw [hc, Complex.cos]
    simp only [dtTone, ctTone]
    push_cast
    field_simp
  have hprod : dtTone (-Ω) 1 * dtTone Ω 1 = 1 := by
    simp only [dtTone, ctTone, ← Complex.exp_add]
    simp
  have hdenom_real : (1 - (r : ℂ) * dtTone (-Ω) 1) * (1 - (r : ℂ) * dtTone Ω 1) =
      ((1 - 2 * r * Real.cos Ω + r ^ 2 : ℝ) : ℂ) := by
    calc (1 - (r : ℂ) * dtTone (-Ω) 1) * (1 - (r : ℂ) * dtTone Ω 1)
        = 1 - (r : ℂ) * (dtTone Ω 1 + dtTone (-Ω) 1) +
            (r : ℂ) ^ 2 * (dtTone (-Ω) 1 * dtTone Ω 1) := by ring
      _ = ((1 - 2 * r * Real.cos Ω + r ^ 2 : ℝ) : ℂ) := by
          rw [hcos, hprod]
          push_cast
          ring
  have hdenom_ne : ((1 - 2 * r * Real.cos Ω + r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← hdenom_real]
    exact mul_ne_zero hz1 hz2
  rw [← hdenom_real]
  field_simp [hz1, hz2]
  calc (1 - (r : ℂ) * dtTone Ω 1) + (1 - (r : ℂ) * dtTone (-Ω) 1) -
        (1 - (r : ℂ) * dtTone (-Ω) 1) * (1 - (r : ℂ) * dtTone Ω 1)
      = 1 - (r : ℂ) ^ 2 * (dtTone (-Ω) 1 * dtTone Ω 1) := by ring
    _ = ((1 - r ^ 2 : ℝ) : ℂ) := by
        rw [hprod]
        push_cast
        ring

/-- Finite-sum form of the rectangular pulse DTFT (Oppenheim Example 5.3). -/
theorem dtFourierTransform_rectPulse_sum (N₁ : ℕ) (Ω : ℝ) :
    dtFourierTransform (dtRectPulse N₁) Ω =
      ∑ k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), dtTone (-Ω) k := by
  unfold dtFourierTransform
  rw [tsum_eq_sum (s := Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_abs : k.natAbs ≤ N₁ := by
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      omega
    simp [dtRectPulse, hk_abs, dtTone, conj_ctTone]
  · intro k hk
    have hk_not : ¬ k.natAbs ≤ N₁ := by
      intro hle
      exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp [dtRectPulse, hk_not]

private lemma ctTone_half_mul_Icc (N₁ : ℕ) (Ω : ℝ) :
    (ctTone (Ω / 2) 1 - ctTone (-Ω / 2) 1) *
        (∑ k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), dtTone (-Ω) k) =
      ctTone (Ω * ((N₁ : ℝ) + 1 / 2)) 1 - ctTone (-Ω * ((N₁ : ℝ) + 1 / 2)) 1 := by
  induction N₁ with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, dtTone,
      Int.cast_zero, ctTone_zero, mul_one, zero_add]
    have hL : Ω / 2 = Ω * (1 / 2) := by ring
    have hR : -Ω / 2 = -Ω * (1 / 2) := by ring
    rw [hL, hR]
  | succ N₁ ih =>
    have hsplit : Finset.Icc (-((N₁ + 1 : ℕ) : ℤ)) ((N₁ + 1 : ℕ) : ℤ) =
        insert (-((N₁ + 1 : ℕ) : ℤ))
          (insert ((N₁ + 1 : ℕ) : ℤ) (Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((N₁ + 1 : ℕ) : ℤ) ∉
        insert ((N₁ + 1 : ℕ) : ℤ) (Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((N₁ + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, mul_add, mul_add, ih]
    have hp1 : ctTone (Ω / 2) 1 * dtTone (-Ω) (-((N₁ + 1 : ℕ) : ℤ)) =
        ctTone (Ω * (((N₁ + 1 : ℕ) : ℝ) + 1 / 2)) 1 := by
      simp only [dtTone, ctTone, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hp2 : ctTone (-Ω / 2) 1 * dtTone (-Ω) (-((N₁ + 1 : ℕ) : ℤ)) =
        ctTone (Ω * ((N₁ : ℝ) + 1 / 2)) 1 := by
      simp only [dtTone, ctTone, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hp3 : ctTone (Ω / 2) 1 * dtTone (-Ω) ((N₁ + 1 : ℕ) : ℤ) =
        ctTone (-Ω * ((N₁ : ℝ) + 1 / 2)) 1 := by
      simp only [dtTone, ctTone, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hp4 : ctTone (-Ω / 2) 1 * dtTone (-Ω) ((N₁ + 1 : ℕ) : ℤ) =
        ctTone (-Ω * (((N₁ + 1 : ℕ) : ℝ) + 1 / 2)) 1 := by
      simp only [dtTone, ctTone, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
        (ctTone (Ω / 2) 1 - ctTone (-Ω / 2) 1) * dtTone (-Ω) (-((N₁ + 1 : ℕ) : ℤ)) +
            ((ctTone (Ω / 2) 1 - ctTone (-Ω / 2) 1) * dtTone (-Ω) ((N₁ + 1 : ℕ) : ℤ) +
              (ctTone (Ω * ((N₁ : ℝ) + 1 / 2)) 1 - ctTone (-Ω * ((N₁ : ℝ) + 1 / 2)) 1))
          = (ctTone (Ω / 2) 1 * dtTone (-Ω) (-((N₁ + 1 : ℕ) : ℤ)) -
              ctTone (-Ω / 2) 1 * dtTone (-Ω) (-((N₁ + 1 : ℕ) : ℤ))) +
              ((ctTone (Ω / 2) 1 * dtTone (-Ω) ((N₁ + 1 : ℕ) : ℤ) -
                ctTone (-Ω / 2) 1 * dtTone (-Ω) ((N₁ + 1 : ℕ) : ℤ)) +
                (ctTone (Ω * ((N₁ : ℝ) + 1 / 2)) 1 - ctTone (-Ω * ((N₁ : ℝ) + 1 / 2)) 1)) := by
              ring
      _ = ctTone (Ω * (((N₁ + 1 : ℕ) : ℝ) + 1 / 2)) 1 -
            ctTone (-Ω * (((N₁ + 1 : ℕ) : ℝ) + 1 / 2)) 1 := by
          rw [hp1, hp2, hp3, hp4]; ring

/-- Closed-form Dirichlet-kernel DTFT of the discrete rectangular pulse
`dtRectPulse N₁` (Oppenheim Example 5.3, eq. 5.13). -/
theorem dtFourierTransform_rectPulse (N₁ : ℕ) (Ω : ℝ) :
    dtFourierTransform (dtRectPulse N₁) Ω =
      if Complex.sin ((Ω / 2 : ℝ) : ℂ) = 0 then (((2 * N₁ + 1 : ℕ) : ℝ) : ℂ)
      else Complex.sin (((((N₁ : ℝ) + 1 / 2) * Ω : ℝ) : ℂ)) /
        Complex.sin ((Ω / 2 : ℝ) : ℂ) := by
  rw [dtFourierTransform_rectPulse_sum]
  have hsin_half : (2 : ℂ) * Complex.I * Complex.sin ((Ω / 2 : ℝ) : ℂ) =
      ctTone (Ω / 2) 1 - ctTone (-Ω / 2) 1 := by
    rw [Complex.sin]
    simp only [ctTone, mul_one, neg_div, Complex.ofReal_neg]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  have hsin_num :
      (2 : ℂ) * Complex.I * Complex.sin (((((N₁ : ℝ) + 1 / 2) * Ω : ℝ) : ℂ)) =
        ctTone (Ω * ((N₁ : ℝ) + 1 / 2)) 1 - ctTone (-Ω * ((N₁ : ℝ) + 1 / 2)) 1 := by
    rw [Complex.sin]
    simp only [ctTone, mul_one, neg_mul, Complex.ofReal_neg]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  by_cases hzero : Complex.sin ((Ω / 2 : ℝ) : ℂ) = 0
  · rw [ite_eq_left_iff.mpr fun h => absurd hzero h]
    have hdiff0 : ctTone (Ω / 2) 1 - ctTone (-Ω / 2) 1 = 0 := by
      rw [← hsin_half, hzero, mul_zero]
    have heq_half : ctTone (Ω / 2) 1 = ctTone (-Ω / 2) 1 := sub_eq_zero.mp hdiff0
    have htone1 : dtTone (-Ω) 1 = 1 := by
      have hdiv : ctTone (Ω / 2) 1 * ctTone (Ω / 2) 1 = ctTone (-Ω / 2) 1 * ctTone (Ω / 2) 1 :=
        congrArg (· * ctTone (Ω / 2) 1) heq_half
      have hL : ctTone (Ω / 2) 1 * ctTone (Ω / 2) 1 = ctTone Ω 1 := by
        simp only [ctTone, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hR : ctTone (-Ω / 2) 1 * ctTone (Ω / 2) 1 = 1 := by
        simp only [ctTone, ← Complex.exp_add]
        have he : (↑(-Ω / 2 * 1) * Complex.I + ↑(Ω / 2 * 1) * Complex.I : ℂ) = 0 := by
          push_cast; ring
        rw [he, Complex.exp_zero]
      rw [hL, hR] at hdiv
      have hinv : ctTone (-Ω) 1 = (ctTone Ω 1)⁻¹ := by
        simp only [ctTone, ← Complex.exp_neg]
        congr 1; push_cast; ring
      simpa [dtTone, hdiv] using hinv
    have htonek : ∀ k : ℤ, dtTone (-Ω) k = 1 := by
      intro k
      have hk : dtTone (-Ω) k = (dtTone (-Ω) 1) ^ k := by
        simp only [dtTone, ctTone, ← Complex.exp_intCast_mul]
        congr 1; push_cast; ring
      rw [hk, htone1, one_zpow]
    calc
        (∑ k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), dtTone (-Ω) k)
          = ∑ _k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), (1 : ℂ) :=
            Finset.sum_congr rfl fun k _ => htonek k
      _ = (((Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)).card : ℕ) : ℂ) := by simp
      _ = (((2 * N₁ + 1 : ℕ) : ℝ) : ℂ) := by
          have hcard : (Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)).card = 2 * N₁ + 1 := by
            rw [Int.card_Icc]
            omega
          rw [hcard]
          norm_cast
  · rw [ite_eq_right_iff.mpr fun h => absurd h hzero]
    have hmul := ctTone_half_mul_Icc N₁ Ω
    rw [← hsin_half, ← hsin_num] at hmul
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hne : (2 : ℂ) * Complex.I * Complex.sin ((Ω / 2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero h2I hzero
    exact eq_div_of_mul_eq hzero (mul_left_cancel₀ h2I (by
      calc (2 : ℂ) * Complex.I *
              ((∑ k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), dtTone (-Ω) k) *
                Complex.sin ((Ω / 2 : ℝ) : ℂ))
          = ((2 : ℂ) * Complex.I * Complex.sin ((Ω / 2 : ℝ) : ℂ)) *
              (∑ k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), dtTone (-Ω) k) := by ring
        _ = (2 : ℂ) * Complex.I *
              Complex.sin (((((N₁ : ℝ) + 1 / 2) * Ω : ℝ) : ℂ)) := hmul))

/-- Ideal discrete-time lowpass filter inverse pair (`0 < W < π`, Example 5.4):
`dtFourierInv (dtIdealLowpassSpectrum W) n = dtIdealLowpass W n`. -/
theorem dtFourierInv_idealLowpass {W : ℝ} (hW : 0 < W) (hWpi : W < Real.pi) (n : ℤ) :
    dtFourierInv (dtIdealLowpassSpectrum W) n = dtIdealLowpass W n := by
  rw [dtFourierInv_eq_ctFourierCoeff]
  unfold dtIdealLowpassSpectrum dtIdealLowpass
  have htwo : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hhalf : W < (2 * Real.pi) / 2 := by linarith
  rw [ctFourierCoeff_squareWave htwo hW hhalf (-n)]
  by_cases hn : n = 0
  · subst hn
    simp only [neg_zero, ↓reduceIte]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  · have hn_neg : -n ≠ 0 := neg_ne_zero.mpr hn
    rw [ite_eq_right_iff.mpr fun h => absurd h hn_neg,
      ite_eq_right_iff.mpr fun h => absurd h hn]
    rw [ctFundamentalFreq_two_pi]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    simp only [Complex.ofReal_one, mul_one, Int.cast_neg, Complex.ofReal_neg, neg_mul,
      Complex.sin_neg, Complex.ofReal_mul]
    push_cast
    rw [mul_comm (n : ℂ) (W : ℂ)]
    field_simp [hpi, hnC]

end SignalProcessingLib
