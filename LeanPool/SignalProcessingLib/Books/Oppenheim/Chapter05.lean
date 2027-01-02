/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Books.Oppenheim.Examples05
public import LeanPool.SignalProcessingLib.Signals.DTFourierTransform
public import LeanPool.SignalProcessingLib.Signals.DTFourierTransformProperties
public import LeanPool.SignalProcessingLib.Systems.DifferenceFreqResponse

/-!
# Signals and Systems, Chapter 5

A companion to A. V. Oppenheim, A. S. Willsky and S. H. Nawab, second edition.
Reusable definitions and theorems live in the topic modules. This file and
`Examples05` connect them across Sections 5.1 through 5.8.

* 5.1–5.2 Aperiodic discrete-time representation, `2π`-periodicity, inversion,
  and Table 5.2 pairs — `dtFourierTransform`, `dtFourierInv`,
  `dtFourierTransform_periodic`, `dtFourierTransform_continuous`,
  `dtFourierInv_dtFourierTransform`, `dtFourierTransform_injective`,
  `dtFourierTransform_dtImpulse`, `dtFourierTransform_rightGeometric`,
  `dtFourierTransform_symmetricGeometric`, `dtFourierTransform_rectPulse`, and
  `dtFourierInv_idealLowpass`.
* 5.3–5.6 Properties, Table 5.1, convolution, multiplication, and Parseval —
  `dtFourierTransform_add`, `dtFourierTransform_shift`,
  `dtFourierTransform_modulate`, `dtFourierTransform_cos_modulate`,
  `dtFourierTransform_reflect`, `dtFourierTransform_timeExpand`,
  `dtFourierTransform_firstDiff`, `hasDerivAt_dtFourierTransform`,
  `dtFourierTransform_dtConv`, `dtFourierTransform_mul`, and
  `dtFourierTransform_parseval`.
* 5.8 Difference-equation LTI systems — `dtPolyEvalExp`,
  `differenceFreqResponse`, `DifferenceEq.toComplex`,
  `dtFourierTransform_differenceEq`, `differenceEq_dtTone_eigenfunction`,
  first-order IIR, second-order digital resonator, and FIR moving-average
  models.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter05

/-- Analysis, `2π`-periodicity, continuity, bilateral inversion, and Parseval
energy theorem for an `ℓ¹` discrete-time sequence. -/
theorem dt_fourier_transform_summary {x : DTSignal ℂ} (hx : Summable (fun n : ℤ => ‖x n‖)) :
    Function.Periodic (dtFourierTransform x) (2 * Real.pi) ∧
      Continuous (dtFourierTransform x) ∧
      (∀ n : ℤ, dtFourierInv (dtFourierTransform x) n = x n) ∧
      HasDTEnergy x
        ((1 / (2 * Real.pi)) * ∫ Ω in (0 : ℝ)..(2 * Real.pi), ‖dtFourierTransform x Ω‖ ^ 2) :=
  ⟨dtFourierTransform_periodic x,
    dtFourierTransform_continuous hx,
    dtFourierInv_dtFourierTransform hx,
    dtEnergy_of_dtFourierTransform hx⟩

/-- Duality between discrete-time convolution and `2π`-periodic frequency-domain
multiplication, together with time multiplication ↔ periodic frequency
convolution. -/
theorem dt_conv_mul_duality_summary {x y : DTSignal ℂ}
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖)) (Ω : ℝ) :
    dtFourierTransform (dtConv x y) Ω =
      dtFourierTransform x Ω * dtFourierTransform y Ω ∧
      dtFourierTransform (fun n => x n * y n) Ω =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ctPeriodicConv (2 * Real.pi) (dtFourierTransform x) (dtFourierTransform y) Ω :=
  ⟨dtFourierTransform_dtConv hx hy Ω, dtFourierTransform_mul hx hy Ω⟩

/-- Difference-equation frequency-response relation and steady-state
complex-exponential eigenfunction property. -/
theorem dt_difference_freq_response_summary {N M : ℕ} {a b : ℕ → ℂ} {x y : DTSignal ℂ}
    (hde : DifferenceEq N M a b x y)
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖))
    {Ω : ℝ} (hdenom : dtPolyEvalExp N a Ω ≠ 0) :
    dtFourierTransform y Ω =
      differenceFreqResponse N M a b Ω * dtFourierTransform x Ω ∧
      DifferenceEq N M a b (dtTone Ω)
        (fun n => differenceFreqResponse N M a b Ω * dtTone Ω n) :=
  ⟨dtFourierTransform_differenceEq hde hx hy hdenom,
    differenceEq_dtTone_eigenfunction a b hdenom⟩

end SignalProcessingLib.Books.Oppenheim.Chapter05
