/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteGeneratingDerivatives

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory FourierTransform

namespace C112.Hermite

private def kernel (τ : ℝ) (y x : ℝ) : ℂ :=
  Complex.exp (-chirp τ * (x : ℂ) ^ 2 / 2 - 2 * chirp τ * (x : ℂ) * (y : ℂ))

private def outputChirp (τ : ℝ) (y : ℝ) : ℂ :=
  Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2)

private def gaussianPrefactor (τ : ℝ) : ℂ :=
  ((Real.pi : ℂ) / ((1 + chirp τ) / 2)) ^ (1 / 2 : ℂ)

private lemma kernel_norm (τ y x : ℝ) : ‖kernel τ y x‖ = 1 := by
  rw [kernel, Complex.norm_exp]
  have h : -chirp τ * (x : ℂ) ^ 2 / 2 - 2 * chirp τ * (x : ℂ) * (y : ℂ) =
      ((-(τ / Real.sqrt 3) * x ^ 2 / 2 - 2 * (τ / Real.sqrt 3) * x * y : ℝ) : ℂ) * Complex.I := by
    unfold chirp
    push_cast
    ring
  rw [h]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private lemma generating_rotation (τ : ℝ) (hτ : τ ^ 2 = 1) (y : ℝ) (n : ℕ) :
    (fun z => outputChirp τ y * ∫ x, kernel τ y x * generatingTerm n z x) =
      fun z => (gaussianPrefactor τ * phase τ ^ n) *
        generatingTerm n (phase τ * z) y := by
  induction n with
  | zero =>
    funext z
    simpa [outputChirp, kernel, generatingTerm, gaussianPrefactor] using
      coherent_chirp_integral τ hτ z y
  | succ n ih =>
    funext z
    have hK : AEStronglyMeasurable (kernel τ y) volume := by
      unfold kernel
      exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp
        (-chirp τ * (x : ℂ) ^ 2 / 2 - 2 * chirp τ * (x : ℂ) * (y : ℂ)))).aestronglyMeasurable
    have hL := (integral_generatingTerm_deriv (kernel τ y) hK (kernel_norm τ y) n z).const_mul
      (outputChirp τ y)
    have hphase : HasDerivAt (fun w : ℂ => phase τ * w) (phase τ) z := by
      simpa using (hasDerivAt_id z).const_mul (phase τ)
    have hR := ((generatingTerm_deriv n (phase τ * z) y).comp z hphase).const_mul
      (gaussianPrefactor τ * phase τ ^ n)
    change HasDerivAt (fun w => gaussianPrefactor τ * phase τ ^ n * generatingTerm n (phase τ *
      w) y) _ z at hR
    have he := congrArg (fun f : ℂ → ℂ => deriv f z) ih
    rw [hL.deriv, hR.deriv] at he
    rw [pow_succ]
    convert he using 1
    ring

/-- Every actual Hermite Gaussian is a mode of the physical chirped Fourier
integral. The same prefactor occurs in every mode. -/
theorem raw_chirp_rotation (τ : ℝ) (hτ : τ ^ 2 = 1) (y : ℝ) (n : ℕ) :
    Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) *
        (∫ x : ℝ, Complex.exp (-chirp τ * (x : ℂ) ^ 2 / 2 -
          2 * chirp τ * (x : ℂ) * (y : ℂ)) * (raw n x : ℂ)) =
      ((Real.pi : ℂ) / ((1 + chirp τ) / 2)) ^ (1 / 2 : ℂ) * phase τ ^ n * (raw n y : ℂ) := by
  have h := congrFun (generating_rotation τ hτ y n) 0
  simpa only [outputChirp, kernel, gaussianPrefactor, mul_zero, generatingTerm_zero] using h

/-- Both endpoint Fourier transports send a literal Hermite mode to the
same mode in x′, with the computed cube-root phase for its index. -/
theorem raw_free_fourierInv (τ : ℝ) (hτ : τ ^ 2 = 1) (y : ℝ) (n : ℕ) :
    Complex.exp (-chirp τ * (y : ℂ) ^ 2 / 2) *
      𝓕⁻ (fun u : ℝ => Complex.exp ((-(τ * u ^ 2) : ℝ) * Complex.I) *
        (raw n (momentumScale * u) : ℂ)) (rotatedFourierCoordinate τ y) =
      (momentumScale⁻¹ : ℝ) • (((Real.pi : ℂ) / ((1 + chirp τ) / 2)) ^ (1 / 2 : ℂ) *
        phase τ ^ n * (raw n y : ℂ)) := by
  rw [physical_kernel_fourierInv τ (fun x => (raw n x : ℂ)) y, mul_smul_comm]
  exact congrArg ((momentumScale⁻¹ : ℝ) • ·) (raw_chirp_rotation τ hτ y n)


end C112.Hermite
