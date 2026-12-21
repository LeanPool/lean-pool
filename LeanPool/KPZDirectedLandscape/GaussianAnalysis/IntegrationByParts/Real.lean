/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import LeanPool.KPZDirectedLandscape.GaussianAnalysis.HeatKernel.Derivatives
import Mathlib.Tactic

/-!
# Gaussian integration by parts on the real line

For `X` a standard normal random variable and `q` a `C¹` function with `q` and `q'` bounded,
`E[q'(X)] = E[X q(X)]`, with both integrands integrable. The standard normal density `φ` satisfies
`φ'(x) = -x φ(x)`.
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory

/-- The standard Gaussian density derivative used in [BI-5.1]. -/
theorem hasDerivAt_gaussianPDFReal_standard (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simpa only [sub_zero, NNReal.mk_one, div_one] using
    hasDerivAt_gaussianPDFReal_space (by norm_num : (0 : ℝ) < 1) x 0

private theorem integrable_standard_density_mul {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hf
  have hw := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hw

/-- The bounded C1 Gaussian Stein identity used in [BI-5.1], with both integrability claims. -/
theorem integral_deriv_gaussianReal_standard (q : ℝ → ℝ) (hq : ContDiff ℝ 1 q)
    (hb : ∃ C : ℝ, ∀ x, ‖q x‖ ≤ C ∧ ‖deriv q x‖ ≤ C) :
    Integrable (deriv q) (gaussianReal 0 1) ∧
    Integrable (fun x => x * q x) (gaussianReal 0 1) ∧
    (∫ x, deriv q x ∂gaussianReal 0 1) =
      ∫ x, x * q x ∂gaussianReal 0 1 := by
  obtain ⟨C, hC⟩ := hb
  have hqi : Integrable q (gaussianReal 0 1) := by
    refine (integrable_const C).mono' hq.continuous.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (hC x).1
  have hdi : Integrable (deriv q) (gaussianReal 0 1) := by
    refine (integrable_const C).mono'
      (hq.continuous_deriv le_rfl).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (hC x).2
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    IsGaussian.integrable_id
  have hxi : Integrable (fun x => x * q x) (gaussianReal 0 1) := by
    refine (hid.norm.mul_const C).mono'
      (continuous_id.mul hq.continuous).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x).1 (norm_nonneg x)
  refine ⟨hdi, hxi, ?_⟩
  have hwq := integrable_standard_density_mul hqi
  have hwd := integrable_standard_density_mul hdi
  have hwx := integrable_standard_density_mul hxi
  have hwn : Integrable
      (fun x => (-x * gaussianPDFReal 0 1 x) * q x) := by
    refine hwx.neg.congr (ae_of_all _ fun x => ?_)
    dsimp
    ring
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hasDerivAt_gaussianPDFReal_standard x)
    (fun x _ => (hq.differentiable one_ne_zero x).hasDerivAt)
    hwd hwn hwq
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero,
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
  change (∫ x, gaussianPDFReal 0 1 x * deriv q x) =
    ∫ x, gaussianPDFReal 0 1 x * (x * q x)
  calc
    _ = -(∫ x, (-x * gaussianPDFReal 0 1 x) * q x) := hi
    _ = _ := by
      rw [← integral_neg]
      congr 1
      funext x
      ring

end GaussianAnalysis
end
