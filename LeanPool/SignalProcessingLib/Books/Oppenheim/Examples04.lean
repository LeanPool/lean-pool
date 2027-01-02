/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierTransformProperties
public import LeanPool.SignalProcessingLib.Systems.DifferentialFreqResponse

/-!
# Chapter 4 applications

Selected worked examples and derivations from Chapter 4 of Oppenheim, Willsky
and Nawab, second edition (`CTFourierTransform`, `CTFourierTransformProperties`,
and `DifferentialFreqResponse`).
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter04

open MeasureTheory

/-- Integrability of the symmetric rectangular pulse `ctRectPulse T₁` (`0 < T₁`). -/
lemma integrable_ctRectPulse {T₁ : ℝ} (_hT₁ : 0 < T₁) :
    Integrable (ctRectPulse T₁) := by
  have hind : ctRectPulse T₁ =ᵐ[volume] (Set.Icc (-T₁) T₁).indicator (fun _ => (1 : ℂ)) := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -T₁ ∧ t ≠ T₁ :=
      Filter.Eventually.and (ae_iff.mpr (by simp)) (ae_iff.mpr (by simp))
    filter_upwards [hne] with t ⟨ht1, ht2⟩
    by_cases hIcc : t ∈ Set.Icc (-T₁) T₁
    · have habs : |t| < T₁ :=
        abs_lt.mpr ⟨lt_of_le_of_ne hIcc.1 (Ne.symm ht1), lt_of_le_of_ne hIcc.2 ht2⟩
      simp [ctRectPulse, Set.indicator, hIcc, habs]
    · have hnot : ¬ |t| < T₁ := by
        intro habs
        exact hIcc ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
      simp [ctRectPulse, Set.indicator, hIcc, hnot]
  rw [integrable_congr hind]
  exact (integrableOn_const (C := (1 : ℂ)) (hs := by simp)).integrable_indicator
    measurableSet_Icc

/-- Example 4.1 / Energy density check: the squared magnitude spectrum of the
causal exponential `e^{-at} u(t)` (`a > 0`) equals `1 / (a² + ω²)`, matching its
time-domain energy `1 / (2a)`. -/
theorem ct_rightExponential_spectrum_sq {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ‖ctFourierTransform (fun t => (rightExponential a t : ℂ)) ω‖ ^ 2 = 1 / (a ^ 2 + ω ^ 2) := by
  rw [ctFourierTransform_rightExponential ha ω, norm_div, norm_one, one_div, inv_pow,
    ← Complex.normSq_eq_norm_sq]
  have hns : Complex.normSq ((a : ℂ) + (ω : ℂ) * Complex.I) = a ^ 2 + ω ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [hns, one_div]

/-- Example 4.2: the two-sided exponential `e^{-a|t|}` (`a > 0`) is real and
even, so its Fourier transform `2a / (a² + ω²)` is real-valued and even. -/
theorem ct_symmetricExp_pair_and_symmetry {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ctFourierTransform (ctSymmetricExp a) ω =
      (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + (ω : ℂ) ^ 2) ∧
      ctFourierTransform (ctSymmetricExp a) (-ω) = ctFourierTransform (ctSymmetricExp a) ω ∧
      (ctFourierTransform (ctSymmetricExp a) ω).im = 0 := by
  have hreal : ∀ t : ℝ, star (ctSymmetricExp a t) = ctSymmetricExp a t := by
    intro t
    unfold ctSymmetricExp
    rw [Complex.star_def, Complex.conj_ofReal]
  have heven : Function.Even (ctSymmetricExp a) := by
    intro t; simp [ctSymmetricExp, abs_neg]
  exact ⟨ctFourierTransform_symmetricExp ha ω,
    ctFourierTransform_even heven ω,
    ctFourierTransform_real_even_im hreal heven ω⟩

/-- Example 4.4 / 4.5 (shifted rectangular pulse): delaying `ctRectPulse T₁`
by `t₀` multiplies its `2 sin(ω T₁) / ω` spectrum by `e^{-jωt₀}`. -/
theorem ct_shifted_rectPulse_transform {T₁ : ℝ} (hT₁ : 0 < T₁) (t₀ ω : ℝ) :
    ctFourierTransform (shift t₀ (ctRectPulse T₁)) ω =
      ctTone (-ω) t₀ *
        (if ω = 0 then ((2 * T₁ : ℝ) : ℂ)
         else (2 : ℂ) * Complex.sin ((ω * T₁ : ℝ)) / (ω : ℂ)) := by
  rw [ctFourierTransform_shift (integrable_ctRectPulse hT₁) t₀ ω,
    ctFourierTransform_rectPulse hT₁ ω]

/-- Example 4.16: convolution of two causal exponentials `e^{-at} u(t)` and
`e^{-bt} u(t)` (`a > 0`, `b > 0`) has Fourier transform `1 / ((a + jω)(b + jω))`. -/
theorem ct_causal_exponential_conv_transform {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ω : ℝ) :
    ctFourierTransform
      (ctConv (fun t => (rightExponential a t : ℂ))
        (fun t => (rightExponential b t : ℂ))) ω =
      1 / (((a : ℂ) + (ω : ℂ) * Complex.I) * ((b : ℂ) + (ω : ℂ) * Complex.I)) := by
  have ha_int : Integrable (fun t => (rightExponential a t : ℂ)) :=
    ((integrable_rightExponential_iff a).mpr ha).ofReal
  have hb_int : Integrable (fun t => (rightExponential b t : ℂ)) :=
    ((integrable_rightExponential_iff b).mpr hb).ofReal
  rw [ctFourierTransform_ctConv ha_int hb_int ω,
    ctFourierTransform_rightExponential ha ω,
    ctFourierTransform_rightExponential hb ω, one_div_mul_one_div]

/-- Example 4.24 / § 4.7: a second-order damped RLC system with `ζ > 0`,
`ωₙ > 0` admits steady-state `e^{jωt}` response with DC gain `1` and resonant
value `-j / (2ζ)`. -/
theorem ct_rlc_steady_state_summary {ζ ωn : ℝ} (hζ : 0 < ζ) (hωn : 0 < ωn) :
    (∀ ω : ℝ, ComplexDifferentialEq 2 0 (secondOrderCoeffA ζ ωn) (secondOrderCoeffB ωn)
      (ctTone ω)
      (fun t => differentialFreqResponse 2 0 (secondOrderCoeffA ζ ωn)
        (secondOrderCoeffB ωn) ω * ctTone ω t)) ∧
      differentialFreqResponse 2 0 (secondOrderCoeffA ζ ωn) (secondOrderCoeffB ωn) 0 = 1 ∧
      differentialFreqResponse 2 0 (secondOrderCoeffA ζ ωn) (secondOrderCoeffB ωn) ωn =
        -Complex.I / (2 * (ζ : ℂ)) :=
  ⟨fun ω => differentialEq_ctTone_eigenfunction _ _ (polyEvalJOmega_secondOrder_ne_zero hζ hωn ω),
    differentialFreqResponse_secondOrder_zero hωn.ne' ζ,
    differentialFreqResponse_secondOrder_resonant hζ.ne' hωn.ne'⟩

end SignalProcessingLib.Books.Oppenheim.Chapter04
