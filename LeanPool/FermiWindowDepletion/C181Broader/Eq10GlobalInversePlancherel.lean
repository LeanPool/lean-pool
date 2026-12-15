/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PhysicalAutocorrelation
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10PositiveFourierMass
/-! # Global L² mass of the classical inverse Fourier integral

Autocorrelation gives the L² mass of the positive-sign synthesis of an L¹∩L² coefficient. -/
public section
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform
namespace C181Broader
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- The classical inverse integral of every L¹∩L² global physical coefficient is
itself in L², with exactly the original mass. This covers in particular all L²
coefficients supported on the finite manuscript cycle preimage. -/
theorem eq10Classical_inverse_global_mass (f : Lp ℂ 2 (volume : Measure V))
    (hf : Integrable (⇑f) volume) :
    MemLp (𝓕⁻ (⇑f) : V → ℂ) 2 volume ∧
    (∫ x, ‖(𝓕⁻ (⇑f) : V → ℂ) x‖ ^ 2) = ‖f‖ ^ 2 := by
  let C := eq10CoeffCorrelation (⇑f)
  have spec (w : V) : 𝓕 C w = ((‖(𝓕⁻ (⇑f) : V → ℂ) w‖ ^ 2 : ℝ) : ℂ) :=
    eq10CoeffCorrelation_fourier hf w
  have hp (w : V) : 𝓕 C w = (‖𝓕 C w‖ : ℂ) := by
    rw [spec, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  obtain ⟨hi, hm⟩ := positiveFourier_mass (eq10CoeffCorrelation_integrable hf)
    (eq10CoeffCorrelation_continuous f).continuousAt hp
  have er (x : V) : (𝓕 C x).re = ‖(𝓕⁻ (⇑f) : V → ℂ) x‖ ^ 2 := by rw [spec, Complex.ofReal_re]
  have sq : Integrable (fun x => ‖(𝓕⁻ (⇑f) : V → ℂ) x‖ ^ 2) :=
    hi.re.congr (Eventually.of_forall er)
  have cts : Continuous (𝓕⁻ (⇑f) : V → ℂ) := by
    apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar _ hf
    change Continuous (fun p : V × V => -inner ℝ p.1 p.2)
    exact continuous_inner.neg
  refine ⟨(memLp_two_iff_integrable_sq_norm cts.aestronglyMeasurable).mpr sq, ?_⟩
  calc
    _ = ∫ x, (𝓕 C x).re := integral_congr_ae (Eventually.of_forall fun x => (er x).symm)
    _ = (∫ x, 𝓕 C x).re := by simpa only [RCLike.re_eq_complex_re] using integral_re hi
    _ = (C 0).re := congrArg Complex.re hm
    _ = _ := by rw [show C 0 = ((‖f‖^2 : ℝ) : ℂ) from eq10CoeffCorrelation_zero f,
      Complex.ofReal_re]

end C181Broader
