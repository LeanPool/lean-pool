/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Books.Oppenheim.Examples04
public import LeanPool.SignalProcessingLib.Signals.CTFourierTransform
public import LeanPool.SignalProcessingLib.Signals.CTFourierTransformProperties
public import LeanPool.SignalProcessingLib.Systems.DifferentialFreqResponse

/-!
# Signals and Systems, Chapter 4

A companion to A. V. Oppenheim, A. S. Willsky and S. H. Nawab, second edition.
Reusable definitions and theorems live in the topic modules. This file and
`Examples04` connect them across Sections 4.1 through 4.7.

* 4.1–4.2 Aperiodic representation, inversion, and transform pairs —
  `ctFourierTransform`, `ctFourierInv`, `ctFourierTransform_continuous`,
  `ctFourierTransform_tendsto_zero`, `ctFourierInv_ctFourierTransform`,
  `ctFourierTransform_rightExponential`, `ctFourierTransform_symmetricExp`,
  `ctFourierTransform_rectPulse`, `ctFourierTransform_gaussian`, and
  `ctFourierInv_rectPulse`.
* 4.3 Properties and Table 4.1 — `ctFourierTransform_add`,
  `ctFourierTransform_smul`, `ctFourierTransform_shift`,
  `ctFourierTransform_modulate`, `ctFourierTransform_cos_modulate`,
  `ctFourierTransform_reflect`, `ctFourierTransform_scale`,
  `ctFourierTransform_conj`, `ctFourierTransform_deriv`,
  `hasDerivAt_ctFourierTransform`, `ctFourierTransform_duality`, and
  `ctFourierTransform_parseval`.
* 4.4–4.5 Convolution and multiplication duality —
  `ctFourierTransform_ctConv` and `ctFourierTransform_mul`.
* 4.7 Differential-equation LTI systems — `ComplexDifferentialEq`,
  `DifferentialEq.toComplex`, `polyEvalJOmega`, `differentialFreqResponse`,
  `ctFourierTransform_iteratedDeriv`, `ctFourierTransform_differentialEq`,
  `differentialEq_ctTone_eigenfunction`, and first/second-order RLC models.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter04

open MeasureTheory

/-- Analysis, regularity, inversion, and Parseval energy relation for an `L¹`
continuous signal with `L¹` Fourier transform. -/
theorem ct_fourier_transform_summary {x : CTSignal ℂ}
    (hc : Continuous x) (hx : Integrable x) (hX : Integrable (ctFourierTransform x)) :
    Continuous (ctFourierTransform x) ∧
      Filter.Tendsto (ctFourierTransform x) (Filter.cocompact ℝ) (nhds 0) ∧
      ctFourierInv (ctFourierTransform x) = x ∧
      HasCTEnergy x ((1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖ctFourierTransform x ω‖ ^ 2) :=
  ⟨ctFourierTransform_continuous hx,
    ctFourierTransform_tendsto_zero x,
    ctFourierInv_ctFourierTransform hc hx hX,
    ctEnergy_of_ctFourierTransform hc hx hX⟩

/-- Duality between time-domain convolution and frequency-domain pointwise
multiplication (and its inverse pair up to `1 / 2π`). -/
theorem ct_conv_mul_duality_summary {x y : CTSignal ℂ}
    (hx : Integrable x) (hy : Integrable y) (hY : Integrable (ctFourierTransform y))
    (hyc : Continuous y) (ω : ℝ) :
    ctFourierTransform (ctConv x y) ω =
      ctFourierTransform x ω * ctFourierTransform y ω ∧
      ctFourierTransform (fun t => x t * y t) ω =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ctConv (ctFourierTransform x) (ctFourierTransform y) ω :=
  ⟨ctFourierTransform_ctConv hx hy ω, ctFourierTransform_mul hx hy hY hyc ω⟩

/-- Differential equation frequency-response relation and steady-state
complex-exponential eigenfunction property. -/
theorem ct_differential_freq_response_summary {N M : ℕ} {a b : ℕ → ℂ} {x y : CTSignal ℂ}
    (hde : ComplexDifferentialEq N M a b x y)
    (hx : ∀ j ≤ M, Integrable (iteratedDeriv j x))
    (hy : ∀ k ≤ N, Integrable (iteratedDeriv k y))
    {ω : ℝ} (hdenom : polyEvalJOmega N a ω ≠ 0) :
    ctFourierTransform y ω =
      differentialFreqResponse N M a b ω * ctFourierTransform x ω ∧
      ComplexDifferentialEq N M a b (ctTone ω)
        (fun t => differentialFreqResponse N M a b ω * ctTone ω t) :=
  ⟨ctFourierTransform_differentialEq hde hx hy hdenom,
    differentialEq_ctTone_eigenfunction a b hdenom⟩

end SignalProcessingLib.Books.Oppenheim.Chapter04
