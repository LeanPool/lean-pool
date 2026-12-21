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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrExtendedKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinor

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The finite-wedge transition CDF from equation (4.7) of Matetski–Quastel–Remenik,
Acta Math. 227 (2021), as its Fredholm series (A.1).
The polynomial conjugation (4.6) cancels in each determinant. The finite-wedge comparison
certifies absolute integrability and summability for all these inputs
(landscape.tex lines 668–674 and 685–705). -/
noncomputable def mqrCdf {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ z, fredholmMinor (mqrExtendedKernel h r ξ hξ) z ∂fredholmMinorMeasure b k

end KPZDirectedLandscape

end
