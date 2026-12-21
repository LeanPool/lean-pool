/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.NNReal.Basic

/-! # Capped dyadic ceil -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- Round a time upward to the dyadic mesh of level `n`, capped at `T`. -/
noncomputable def cappedDyadicCeil (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  min T ((⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n)

end PathLaws

end
