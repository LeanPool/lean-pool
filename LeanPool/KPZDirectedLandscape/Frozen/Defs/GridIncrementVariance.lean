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

/-- The Brownian variance accumulated between a grid point and the previous point on
its side of zero, with zero included as the origin (landscape.tex lines 214 and 695–703,
MQR (3.11)). -/
noncomputable def gridIncrementVariance (J : Finset ℝ) (x : J) : ℝ≥0 := by
  classical
  exact Real.toNNReal (2 * (|(x : ℝ)| -
    (insert (0 : ℝ) ((J.filter fun y => 0 < (x : ℝ) * y ∧ |y| < |(x : ℝ)|).image abs)).max'
      (Finset.insert_nonempty _ _)))

end KPZDirectedLandscape

end
