/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.NNReal.Basic

/-! # Occupation exponential bound -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- The explicit exponential moment bound for the occupation estimate at duration `T`. -/
noncomputable def occupationExponentialBound (T α : ℝ≥0) : ℝ :=
  (2 : ℝ) ^ ⌈(T : ℝ) * (1 + 4 * (α : ℝ) ^ 2) / Real.pi⌉₊

end PathLaws

end
