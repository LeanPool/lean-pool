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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HittingAiryKernel

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The common-height integrand in equation (4.5) of the Acta edition of MQR, split at zero
(landscape.tex lines 695–703). -/
noncomputable def mqrHeightIntegrand {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (z : ℝ) : ℝ :=
  let left := hittingAiryKernel h true r (-ξ u.1) z u.2
  let right := hittingAiryKernel h false r (ξ v.1) z v.2
  left * airyKernel r (ξ v.1) z v.2 + airyKernel r (-ξ u.1) z u.2 * right - left * right

end KPZDirectedLandscape

end
