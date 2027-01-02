/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.DTFourierTransformProperties
public import LeanPool.SignalProcessingLib.Systems.DifferenceFreqResponse

/-!
# Chapter 5 applications

Selected worked examples and structural applications from Chapter 5 of
Oppenheim, Willsky and Nawab, second edition (`DTFourierTransform`,
`DTFourierTransformProperties`, and `DifferenceFreqResponse`).
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter05

open MeasureTheory

/-- Example 5.1 / Energy density check: the squared magnitude spectrum of the
causal geometric sequence `rⁿ u[n]` (`|r| < 1`) equals
`1 / (1 - 2 r cos Ω + r²)`. -/
theorem dt_rightGeometric_spectrum_sq {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    ‖dtFourierTransform (fun n => (rightGeometric r n : ℂ)) Ω‖ ^ 2 =
      1 / (1 - 2 * r * Real.cos Ω + r ^ 2) := by
  rw [dtFourierTransform_rightGeometric hr Ω, norm_div, norm_one, one_div, inv_pow,
    ← Complex.normSq_eq_norm_sq, one_div]
  have hns : Complex.normSq (1 - (r : ℂ) * dtTone (-Ω) 1) =
      1 - 2 * r * Real.cos Ω + r ^ 2 := by
    have hre : (dtTone (-Ω) 1).re = Real.cos Ω := by
      change (ctTone (-Ω) ((1 : ℤ) : ℝ)).re = Real.cos Ω
      rw [ctTone_re]
      simp [Real.cos_neg]
    have him : (dtTone (-Ω) 1).im = -Real.sin Ω := by
      change (ctTone (-Ω) ((1 : ℤ) : ℝ)).im = -Real.sin Ω
      rw [ctTone_im]
      simp [Real.sin_neg]
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im, add_zero, zero_sub, hre, him]
    have htrig := Real.cos_sq_add_sin_sq Ω
    nlinarith [htrig]
  rw [hns]

/-- Example 5.2: the two-sided geometric sequence `r^{|n|}` (`|r| < 1`) is
real and even, so its DTFT `(1 - r²) / (1 - 2 r cos Ω + r²)` is purely real
and even. -/
theorem dt_symmetricGeometric_summary {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    dtFourierTransform (dtSymmetricGeometric r) Ω =
      ((1 - r ^ 2 : ℝ) : ℂ) / ((1 - 2 * r * Real.cos Ω + r ^ 2 : ℝ) : ℂ) ∧
      dtFourierTransform (dtSymmetricGeometric r) (-Ω) =
        dtFourierTransform (dtSymmetricGeometric r) Ω ∧
      (dtFourierTransform (dtSymmetricGeometric r) Ω).im = 0 := by
  have hreal : ∀ n : ℤ, star (dtSymmetricGeometric r n) = dtSymmetricGeometric r n := by
    intro n
    unfold dtSymmetricGeometric
    rw [Complex.star_def, Complex.conj_ofReal]
  have heven : Function.Even (dtSymmetricGeometric r) := by
    intro n
    simp [dtSymmetricGeometric, Int.natAbs_neg]
  exact ⟨dtFourierTransform_symmetricGeometric hr Ω,
    dtFourierTransform_even heven Ω,
    dtFourierTransform_real_even_im hreal heven Ω⟩

/-- Example 5.3: the symmetric discrete rectangular pulse `dtRectPulse N₁` has
DC value `2 N₁ + 1` at `Ω = 0` and Dirichlet-kernel ratio away from `2πℤ`. -/
theorem dt_rectPulse_summary (N₁ : ℕ) {Ω : ℝ} (hsin : Complex.sin ((Ω / 2 : ℝ) : ℂ) ≠ 0) :
    dtFourierTransform (dtRectPulse N₁) 0 = (((2 * N₁ + 1 : ℕ) : ℝ) : ℂ) ∧
      dtFourierTransform (dtRectPulse N₁) Ω =
        Complex.sin (((((N₁ : ℝ) + 1 / 2) * Ω : ℝ) : ℂ)) / Complex.sin ((Ω / 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [dtFourierTransform_rectPulse N₁ 0]
    simp
  · rw [dtFourierTransform_rectPulse N₁ Ω, ite_eq_right_iff.mpr fun h => absurd h hsin]

/-- Example 5.4: the inverse DTFT of the `2π`-periodic ideal lowpass box of
cutoff `W ∈ (0, π)` equals `dtIdealLowpass W`, with origin value `W / π`. -/
theorem dt_idealLowpass_summary {W : ℝ} (hW : 0 < W) (hWpi : W < Real.pi) :
    (∀ n : ℤ, dtFourierInv (dtIdealLowpassSpectrum W) n = dtIdealLowpass W n) ∧
      dtFourierInv (dtIdealLowpassSpectrum W) 0 = ((W / Real.pi : ℝ) : ℂ) := by
  refine ⟨dtFourierInv_idealLowpass hW hWpi, ?_⟩
  rw [dtFourierInv_idealLowpass hW hWpi 0]
  simp [dtIdealLowpass]

/-- § 5.3.7: upsampling a causal geometric sequence by factor `k > 0`
compresses its DTFT frequency argument from `Ω` to `k Ω`. -/
theorem dt_upsampled_rightGeometric {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    dtFourierTransform (dtTimeExpand k (fun n => (rightGeometric r n : ℂ))) Ω =
      1 / (1 - (r : ℂ) * dtTone (-((k : ℝ) * Ω)) 1) := by
  have hs : Summable (fun n : ℤ => ‖(rightGeometric r n : ℂ)‖) := by
    simpa using (summable_rightGeometric_iff r).mpr hr
  rw [dtFourierTransform_timeExpand hk hs Ω, dtFourierTransform_rightGeometric hr ((k : ℝ) * Ω)]

/-- Example 5.10 / § 5.4: convolution of two causal geometric sequences
`r₁ⁿ u[n]` and `r₂ⁿ u[n]` (`|r₁| < 1, |r₂| < 1`) transforms to the product
`1 / ((1 - r₁ e^{-jΩ})(1 - r₂ e^{-jΩ}))`. -/
theorem dt_causal_geometric_conv_transform {r₁ r₂ : ℝ} (hr₁ : |r₁| < 1) (hr₂ : |r₂| < 1)
    (Ω : ℝ) :
    dtFourierTransform
      (dtConv (fun n => (rightGeometric r₁ n : ℂ))
        (fun n => (rightGeometric r₂ n : ℂ))) Ω =
      1 / ((1 - (r₁ : ℂ) * dtTone (-Ω) 1) * (1 - (r₂ : ℂ) * dtTone (-Ω) 1)) := by
  have hs₁ : Summable (fun n : ℤ => ‖(rightGeometric r₁ n : ℂ)‖) := by
    simpa using (summable_rightGeometric_iff r₁).mpr hr₁
  have hs₂ : Summable (fun n : ℤ => ‖(rightGeometric r₂ n : ℂ)‖) := by
    simpa using (summable_rightGeometric_iff r₂).mpr hr₂
  rw [dtFourierTransform_dtConv hs₁ hs₂ Ω, dtFourierTransform_rightGeometric hr₁ Ω,
    dtFourierTransform_rightGeometric hr₂ Ω, one_div_mul_one_div]

/-- § 5.8 / Digital resonator: a second-order damped resonator with `|r| < 1`
has nonvanishing denominator and steady-state `e^{jΩn}` response for all `Ω`. -/
theorem dt_digital_resonator_summary {r : ℝ} (hr : |r| < 1) (θ Ω : ℝ) :
    DifferenceEq 2 0 (dtSecondOrderCoeffA r θ) dtSecondOrderCoeffB (dtTone Ω)
      (fun n => differenceFreqResponse 2 0 (dtSecondOrderCoeffA r θ) dtSecondOrderCoeffB Ω *
        dtTone Ω n) ∧
      differenceFreqResponse 2 0 (dtSecondOrderCoeffA r θ) dtSecondOrderCoeffB Ω =
        1 / ((1 - (r : ℂ) * dtTone (θ - Ω) 1) * (1 - (r : ℂ) * dtTone (-(θ + Ω)) 1)) :=
  ⟨differenceEq_dtTone_eigenfunction _ _ (dtPolyEvalExp_secondOrder_ne_zero hr θ Ω),
    differenceFreqResponse_secondOrder r θ Ω⟩

end SignalProcessingLib.Books.Oppenheim.Chapter05
