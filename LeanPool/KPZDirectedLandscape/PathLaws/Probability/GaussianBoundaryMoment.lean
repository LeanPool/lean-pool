/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ExponentialProductMomentChange
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian boundary moment -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PathLaws

/-- The Gaussian integration step in the Brownian mixed-boundary adaptation of
EJS, `PLMId` (approved route, Step 1). An explicit equal-rate terminal law gives
the mixed-rate exponential moment, including integrability. The time and number
of coordinates may be zero, and either positive rate may be larger. -/
theorem integrable_integral_exp_exponentialProduct_of_hasLaw_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (T : ℝ≥0)
    (F : Ω × (Fin n → ℝ) → ℝ) (hF : Measurable F)
    (hLaw : HasLaw (fun z => F z - ∑ i, z.2 i)
      (gaussianReal (a * (T : ℝ)) T)
      (ν.prod (Measure.pi (fun _ : Fin n => expMeasure a)))) :
    Integrable (fun z => Real.exp ((b - a) * F z))
        (ν.prod (Measure.pi (fun _ : Fin n => expMeasure b))) ∧
      (∫ z, Real.exp ((b - a) * F z)
        ∂(ν.prod (Measure.pi (fun _ : Fin n => expMeasure b)))) =
        Real.exp ((T : ℝ) / 2 * (b ^ 2 - a ^ 2) + (n : ℝ) * Real.log (b / a)) := by
  -- The equal-rate terminal law supplies Gaussian exponential integrability.
  have hGaussianInt : Integrable
      (fun z => Real.exp ((b - a) * (F z - ∑ i, z.2 i)))
      (ν.prod (Measure.pi (fun _ : Fin n => expMeasure a))) :=
    hLaw.integrable_comp (integrable_exp_mul_gaussianReal (b - a))
  have hGaussianMoment :
      (∫ z, Real.exp ((b - a) * (F z - ∑ i, z.2 i))
        ∂(ν.prod (Measure.pi (fun _ : Fin n => expMeasure a)))) =
        Real.exp (a * (T : ℝ) * (b - a) + (T : ℝ) * (b - a) ^ 2 / 2) :=
    mgf_gaussianReal hLaw (b - a)
  -- Evaluate the nonnegative integral before passing to a real integral.
  have hGaussianNN :
      (∫⁻ z, ENNReal.ofReal (Real.exp ((b - a) * (F z - ∑ i, z.2 i)))
        ∂(ν.prod (Measure.pi (fun _ : Fin n => expMeasure a)))) =
        ENNReal.ofReal
          (Real.exp (a * (T : ℝ) * (b - a) + (T : ℝ) * (b - a) ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGaussianInt
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)), hGaussianMoment]
  have hfactor : (b / a) ^ n = Real.exp ((n : ℝ) * Real.log (b / a)) := by
    rw [Real.exp_nat_mul, Real.exp_log (div_pos hb ha)]
  -- The accepted density cancellation leaves only the Gaussian moment.
  have hMomentNN :
      (∫⁻ z, ENNReal.ofReal (Real.exp ((b - a) * F z))
        ∂(ν.prod (Measure.pi (fun _ : Fin n => expMeasure b)))) =
        ENNReal.ofReal (Real.exp
          ((T : ℝ) / 2 * (b ^ 2 - a ^ 2) + (n : ℝ) * Real.log (b / a))) := by
    rw [lintegral_exp_exponentialProduct_rate_change ν n a b ha hb F hF,
      hGaussianNN, ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hb.le ha.le) n),
      hfactor, ← Real.exp_add]
    congr 2
    ring
  -- Its finite value proves integrability under the new rate.
  have hfinite :
      (∫⁻ z, ENNReal.ofReal (Real.exp ((b - a) * F z))
        ∂(ν.prod (Measure.pi (fun _ : Fin n => expMeasure b)))) < ∞ := by
    rw [hMomentNN]
    exact ENNReal.ofReal_lt_top
  have hnonneg : 0 ≤ᵐ[ν.prod (Measure.pi (fun _ : Fin n => expMeasure b))]
      (fun z => Real.exp ((b - a) * F z)) :=
    Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)
  have hmeas : Measurable (fun z => Real.exp ((b - a) * F z)) := by fun_prop
  have hInt : Integrable (fun z => Real.exp ((b - a) * F z))
      (ν.prod (Measure.pi (fun _ : Fin n => expMeasure b))) :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 hfinite⟩
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hInt.aestronglyMeasurable,
    hMomentNN, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end PathLaws
