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

/-- The order-`k` determinant integrand (landscape.tex lines 685–691, MQR (A.1)). -/
noncomputable def fredholmMinor {m : ℕ}
    (Q : (Fin m × ℝ) → (Fin m × ℝ) → ℝ) {k : ℕ} (z : Fin k → Fin m × ℝ) : ℝ :=
  (Matrix.of fun i j => Q (z i) (z j)).det

end KPZDirectedLandscape

end
