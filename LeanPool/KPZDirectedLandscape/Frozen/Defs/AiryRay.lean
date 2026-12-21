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

/-- A parameterization of the upward Airy rays in equation (3.10) of the Acta edition of MQR
(landscape.tex lines 695–701). -/
noncomputable def airyRay (u : ℝ) : ℂ :=
  ((|u| / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 * u : ℝ) : ℂ)

end KPZDirectedLandscape

end
