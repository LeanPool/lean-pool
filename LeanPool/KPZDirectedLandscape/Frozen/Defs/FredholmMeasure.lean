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

/-- Counting times Lebesgue measure, restricted to the disjoint half-lines above the
observation thresholds (landscape.tex lines 668–674 and equation (4.7) of the Acta edition
of MQR). -/
noncomputable def fredholmMeasure {m : ℕ} (b : Fin m → ℝ) : Measure (Fin m × ℝ) :=
  (Measure.count.prod volume).restrict {v | b v.1 < v.2}

end KPZDirectedLandscape

end
