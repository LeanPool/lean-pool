/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

import LeanPool.ExtendedRiemannHypothesis.SpectralBooks.GaussianAbsolute
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Absolute first moment of the standard Gaussian

Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/

public section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 :=
  OAI.LinearAlgebra.SpectralBooks.normalized_integral_abs_gaussianReal

end OAI.NumberTheory.Transcendence
