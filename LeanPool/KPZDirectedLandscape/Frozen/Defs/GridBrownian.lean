/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- A sampled Brownian height on the two-sided grid, obtained by adding the increments
on the segment from zero to the site (landscape.tex lines 214 and 695–703). -/
noncomputable def gridBrownian (J : Finset ℝ) (w : J → ℝ) (x : J) : ℝ := by
  classical
  exact ∑ y : J, if 0 < (x : ℝ) * y ∧ |(y : ℝ)| ≤ |(x : ℝ)| then w y else 0

end KPZDirectedLandscape

end
