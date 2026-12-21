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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryRay
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryRayTangent

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The parameterized free Airy integrand in equation (3.10) of the Acta edition of MQR
(landscape.tex lines 695–701). -/
noncomputable def airyIntegrand (r : Set.Ioi (0 : ℝ)) (x z v u : ℝ) : ℂ :=
  Complex.exp ((r : ℝ) * airyRay u ^ 3 / 3 +
    x * airyRay u ^ 2 + (z - v) * airyRay u) * airyRayTangent u / (2 * Real.pi * Complex.I)

end KPZDirectedLandscape

end
