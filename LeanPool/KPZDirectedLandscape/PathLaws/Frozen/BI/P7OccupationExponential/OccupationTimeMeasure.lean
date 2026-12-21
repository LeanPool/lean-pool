/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Occupation time measure -/

@[expose] public section

open MeasureTheory Set

open scoped NNReal

namespace PathLaws

/-- Lebesgue time measure transported to the subtype of times at most `T`. -/
noncomputable def occupationTimeMeasure (T : ℝ≥0) : Measure (Iic T) :=
  (volume : Measure ℝ).comap (fun u : Iic T => (u.val : ℝ))

end PathLaws

end
