/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.SubGaussian.Basic
public import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments

/-!
# Moments of a sub-Gaussian random variable

Let `X` be a real random variable with a sub-Gaussian moment generating function with parameter
`c` (`ProbabilityTheory.HasSubgaussianMGF X c μ`: `e^{tX}` is integrable and `E e^{tX} ≤ e^{c t²/2}`
for every real `t`) under a probability measure `μ`.

* **The variance** (`ProbabilityTheory.HasSubgaussianMGF.variance_le`): `Var X ≤ c`, since
  `E X = 0` and `E X² ≤ c`.
* **The Gaussian moment generating function** (`ProbabilityTheory.integral_exp_mul_gaussianReal`):
  `E e^{tg} = e^{t²/2}` for a standard Gaussian `g`.

Tau Ceti supplies the mean and the second moment
(`ProbabilityTheory.HasSubgaussianMGF.integral_eq_zero`,
`ProbabilityTheory.HasSubgaussianMGF.integral_sq_le`), and the exponential square moment
`E e^{βX²} ≤ (1 - 2cβ)^{-1/2}` for `β ≥ 0` and `2cβ < 1`
(`ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le`,
`ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sq`).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped NNReal

namespace HasSubgaussianMGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
  {X : Ω → ℝ} {c : ℝ≥0}

/-- A random variable with a sub-Gaussian moment generating function with parameter `c` has
variance at most `c`. -/
theorem variance_le (h : HasSubgaussianMGF X c μ) : variance X μ ≤ c := by
  rw [variance_of_integral_eq_zero h.aemeasurable h.integral_eq_zero]
  exact h.integral_sq_le

end HasSubgaussianMGF

/-- `E e^{t g} = e^{t²/2}` for a standard Gaussian `g`. -/
theorem integral_exp_mul_gaussianReal (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  rw [mgf] at h
  simpa only [id, zero_mul, zero_add, NNReal.coe_one, one_mul] using h

end ProbabilityTheory
