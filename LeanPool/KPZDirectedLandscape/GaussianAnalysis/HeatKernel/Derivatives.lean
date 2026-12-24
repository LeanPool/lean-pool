/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Gaussian derivatives used in the mean-value estimate of `eq:heatdiff`. -/

@[expose] public section
namespace GaussianAnalysis
open ProbabilityTheory

/-- The positive-time Gaussian derivative in `eq:heatdiff`.
The time-dependent formula is written explicitly, with the guard `0 < τ`. -/
theorem hasDerivAt_gaussianPDFReal_time {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹ *
      Real.exp (-x ^ 2 / (2 * t)))
      ((x ^ 2 / (2 * τ ^ 2) - 1 / (2 * τ)) *
        gaussianPDFReal 0 (NNReal.mk τ hτ.le) x) τ := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hp : 2 * Real.pi * τ ≠ 0 := by positivity
  have hs : Real.sqrt (2 * Real.pi * τ) ≠ 0 := by positivity
  -- Differentiate the normalizing factor and the exponential separately.
  have hnorm := (((hasDerivAt_id τ).const_mul (2 * Real.pi)).sqrt hp).inv hs
  have hexp := (((hasDerivAt_const τ (-x ^ 2)).div
    ((hasDerivAt_id τ).const_mul 2) (mul_ne_zero (by norm_num) hτ0))).exp
  convert hnorm.mul hexp using 1
  · rfl
  · simp only [gaussianPDFReal, NNReal.coe_mk, sub_zero, id_eq, mul_one,
      Pi.div_apply, Pi.inv_apply]
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * τ by positivity)
    field_simp [hτ0, hs]
    ring_nf at hsq ⊢
    nlinarith

/-- The spatial Gaussian derivative used alongside `eq:heatdiff`. -/
theorem hasDerivAt_gaussianPDFReal_space {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    HasDerivAt (fun a : ℝ => gaussianPDFReal 0 (NNReal.mk τ hτ.le) (a - y))
      (-(x - y) / τ * gaussianPDFReal 0 (NNReal.mk τ hτ.le) (x - y)) x := by
  -- The variance is fixed; only the quadratic exponent varies.
  have hexp := (((((hasDerivAt_id x).sub_const y).pow 2).neg).div_const (2 * τ)).exp
  convert hexp.const_mul (Real.sqrt (2 * Real.pi * τ))⁻¹ using 1
  · funext a
    simp only [gaussianPDFReal, NNReal.coe_mk, sub_zero, id_eq, Pi.neg_apply, Pi.pow_apply]
  · simp only [gaussianPDFReal, NNReal.coe_mk, sub_zero, id_eq, Pi.neg_apply, Pi.pow_apply,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp

end GaussianAnalysis
end
