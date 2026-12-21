/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteOscillator
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-! The scalar kinetic and quadratic trap integrability of the Pass B orbitals. -/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial

namespace C187.PassB

private def gaussianEnvelope (ω x : ℝ) : ℝ :=
  Real.exp ((-ω / 2) * x ^ 2)

private theorem hasDerivAt_gaussianEnvelope (ω x : ℝ) :
    HasDerivAt (gaussianEnvelope ω) (-ω * x * gaussianEnvelope ω x) x := by
  have h := ((hasDerivAt_id' x).pow 2).const_mul (-ω / 2)
  change HasDerivAt (fun y : ℝ => (-ω / 2) * y ^ 2)
    ((-ω / 2) * ((2 : ℝ) * x ^ (2 - 1) * 1)) x at h
  have he : (-ω / 2) * ((2 : ℝ) * x ^ (2 - 1) * 1) = -ω * x := by
    simp only [show (2 - 1 : ℕ) = 1 by decide, pow_one, mul_one]
    ring
  rw [he] at h
  have hh := h.exp
  change HasDerivAt (gaussianEnvelope ω) (gaussianEnvelope ω x * (-ω * x)) x at hh
  simpa only [mul_comm (gaussianEnvelope ω x)] using hh

private theorem hasDerivAt_scaledPolynomial (a : ℝ) (p : ℤ[X]) (x : ℝ) :
    HasDerivAt (fun y : ℝ => aeval (a * y) p) (a * aeval (a * x) (derivative p)) x := by
  have h := (p.hasDerivAt_aeval (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  change HasDerivAt (fun y : ℝ => aeval (a * y) p)
    (aeval (a * x) (derivative p) * (a * 1)) x at h
  rw [mul_comm a (aeval (a * x) (derivative p))]
  simpa only [mul_one] using h

private theorem firstDeriv_gaussianMul (ω a : ℝ) (p : ℤ[X]) :
    deriv (fun x : ℝ => aeval (a * x) p * gaussianEnvelope ω x) =
      fun x => (a * aeval (a * x) (derivative p) - ω * x * aeval (a * x) p) *
        gaussianEnvelope ω x := by
  funext x
  change deriv ((fun y : ℝ => aeval (a * y) p) * gaussianEnvelope ω) x = _
  rw [((hasDerivAt_scaledPolynomial a p x).mul (hasDerivAt_gaussianEnvelope ω x)).deriv]
  ring

private theorem continuous_gaussianEnvelope (ω : ℝ) : Continuous (gaussianEnvelope ω) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gaussianEnvelope ω x).continuousAt

private theorem continuous_scaledPolynomial (a : ℝ) (p : ℤ[X]) :
    Continuous (fun x : ℝ => aeval (a * x) p) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_scaledPolynomial a p x).continuousAt

private theorem memLp_pow_mul_scaledPolynomial_gaussian (ω a : ℝ) (hω : 0 < ω)
    (k : ℕ) (p : ℤ[X]) :
    MemLp (fun x : ℝ => x ^ k * aeval (a * x) p * gaussianEnvelope ω x) 2 volume := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    simp only [map_add, Pi.add_apply]
    ring
  | monomial n c =>
    have hc : Continuous (fun x : ℝ => x ^ k * aeval (a * x) (monomial n c) *
        gaussianEnvelope ω x) :=
      ((continuous_id.pow k).mul (continuous_scaledPolynomial a _)).mul
        (continuous_gaussianEnvelope ω)
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    have hi := (integrable_rpow_mul_exp_neg_mul_sq hω
      (s := (((k + n) * 2 : ℕ) : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))).const_mul
        ((algebraMap ℤ ℝ c) ^ 2 * (a ^ n) ^ 2)
    convert hi using 1
    funext x
    simp only [aeval_monomial, gaussianEnvelope, mul_pow, ← Real.exp_natCast_mul,
      Real.rpow_natCast, pow_mul, pow_add, Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-ω / 2 * x ^ 2) = -ω * x ^ 2 by ring]
    ring

/-- These are the scalar kinetic and oscillator form-domain integrability conditions. -/
theorem hermiteOrbital_form_memLp (ω : ℝ) (hω : 0 < ω) (n : ℕ) :
    MemLp (hermiteOrbital ω n) 2 volume ∧
      MemLp (deriv (hermiteOrbital ω n)) 2 volume ∧
      MemLp (fun x => x * hermiteOrbital ω n x) 2 volume := by
  let a := Real.sqrt (2 * ω)
  let p := hermite n
  have hp0 := memLp_pow_mul_scaledPolynomial_gaussian ω a hω 0 p
  have hp1 := memLp_pow_mul_scaledPolynomial_gaussian ω a hω 1 p
  have hd0 := memLp_pow_mul_scaledPolynomial_gaussian ω a hω 0 (derivative p)
  have horb : hermiteOrbital ω n = fun x : ℝ => aeval (a * x) p * gaussianEnvelope ω x := rfl
  rw [horb]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_zero, one_mul] using hp0
  · rw [firstDeriv_gaussianMul]
    convert (hd0.const_mul a).sub (hp1.const_mul ω) using 1
    funext x
    simp only [pow_zero, one_mul, pow_one, Pi.sub_apply]
    ring
  · simpa only [pow_one, mul_assoc] using hp1


end C187.PassB
