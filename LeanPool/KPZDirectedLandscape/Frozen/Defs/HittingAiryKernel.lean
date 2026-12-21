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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HittingAiryIntegrand

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The Brownian first-hit Airy kernel in equation (3.11) of MQR's Acta edition,
for a finite set of heights on the chosen
half-line (landscape.tex lines 695–703). -/
noncomputable def hittingAiryKernel (h : FiniteWedge) (left : Bool)
    (r : Set.Ioi (0 : ℝ)) (x z v : ℝ) : ℝ :=
  ∑ i : h.sites, ∫ w, hittingAiryIntegrand h left r x z v i w ∂gridGaussian h.sites

end KPZDirectedLandscape

end
