/-
Copyright (c) 2026 The Formal Conjectures Authors and Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors and Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-! # Countable product Gaussian measure -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Pointwise ENNReal

namespace Green54

/-- The infinite-dimensional Gaussian measure γ∞ on ℝ^ℕ,
defined as the countable product of standard Gaussian measures. -/
noncomputable def gaussianMeasureInf : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

end Green54
