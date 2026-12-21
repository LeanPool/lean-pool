/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Bounded gradient test -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis

/-- A continuously differentiable test on `ℝᵐ` with globally bounded derivative. -/
abbrev BoundedGradientTest (m : ℕ) :=
  {f : (Fin m → ℝ) → ℝ // ContDiff ℝ 1 f ∧
    ∃ C : ℝ, ∀ u, ‖fderiv ℝ f u‖ ≤ C}

end GaussianAnalysis

end
