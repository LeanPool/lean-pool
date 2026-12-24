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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMeasure

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The product measure on the order-`k` threshold domain
(landscape.tex lines 685–691, MQR (A.1)). -/
noncomputable def fredholmMinorMeasure {m : ℕ} (b : Fin m → ℝ) (k : ℕ) :
    Measure (Fin k → Fin m × ℝ) :=
  Measure.pi (fun _ : Fin k => fredholmMeasure b)

end KPZDirectedLandscape

end
