/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Oriented interval -/

@[expose] public section

noncomputable section

open Set

namespace GaussianAnalysis

/-- The signed indicator of the oriented interval from zero to `y`. -/
def orientedInterval (y : ℝ) : ℝ → ℝ :=
  (Ioc 0 y).indicator (fun _ => (1 : ℝ)) -
    (Ioc y 0).indicator (fun _ => (1 : ℝ))

end GaussianAnalysis

end
