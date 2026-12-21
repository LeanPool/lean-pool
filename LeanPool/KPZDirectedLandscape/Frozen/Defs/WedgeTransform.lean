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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.WedgeGrid
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.RightHalfPlane
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.WedgeTransformIntegrand

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The Brownian Lebesgue hitting transform for finite wedges on the two open right
half-planes (landscape.tex lines 632–640 and 695–703). -/
noncomputable def wedgeTransform (h : FiniteWedge) (lam mu : RightHalfPlane) : ℂ :=
  ∫ z : ℝ, ∫ w, wedgeTransformIntegrand h lam mu z w ∂gridGaussian (wedgeGrid h)

end KPZDirectedLandscape

end
