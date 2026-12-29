/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gwidth (s : Finset E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, ⨆ x : s, ⟪(x:E),g⟫ ∂(stdGaussian E)

end OAI.NumberTheory.RankCircuits
