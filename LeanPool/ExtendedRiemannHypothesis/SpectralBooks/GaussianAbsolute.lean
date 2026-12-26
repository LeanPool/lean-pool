/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # Absolute first moment of the standard Gaussian -/

@[expose] public section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  rw [TauCeti.Probability.integral_abs_gaussianReal, ← sqrt_mul (by positivity),
    show 2 * π * (2 * ((1 : NNReal) : ℝ) / π) = 2 ^ 2 by push_cast; field_simp,
    sqrt_sq zero_le_two]

end

end SpectralBooks
end LinearAlgebra
end OAI
