/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Probability.Moments.Variance

/-! The log-moment defect used in the Gaussian covariance comparison. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Critical2DKPZ

/-- The Gaussianity defect `Δ(F) = −E F − ½ Var F` (§3.2; the source states it under the
normalisation `E e^F = 1`, which holds for `F = log Zhat` since `E Zhat = 1`). -/
def gaussianityDefect {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℝ) : ℝ :=
  -(∫ ω, F ω ∂P) - Var[F; P] / 2

end Critical2DKPZ

end

end
