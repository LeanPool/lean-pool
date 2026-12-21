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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The variance-`2r` heat kernel at strictly positive duration
(landscape.tex lines 674 and 681–683). -/
noncomputable def heatKernel (r : Set.Ioi (0 : ℝ)) (v w : ℝ) : ℝ :=
  Real.exp (-((v - w) ^ 2) / (4 * r.val)) / Real.sqrt (4 * Real.pi * r.val)

end KPZDirectedLandscape

end
