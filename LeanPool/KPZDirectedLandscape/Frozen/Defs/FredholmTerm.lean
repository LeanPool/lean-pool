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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinor

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- A Fredholm series term of an absolutely integrable minor, with the sign for
`det(I − Q)` (landscape.tex lines 685–691, MQR (A.1)). -/
noncomputable def fredholmTerm {m : ℕ} (b : Fin m → ℝ)
    (Q : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) (k : ℕ)
    (_hQ : Integrable (fredholmMinor Q) (fredholmMinorMeasure b k)) : ℝ :=
  (-1 : ℝ) ^ k / (k.factorial : ℝ) * ∫ z, fredholmMinor Q z ∂fredholmMinorMeasure b k

end KPZDirectedLandscape

end
