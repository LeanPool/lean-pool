/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Potential occupation -/

@[expose] public section

open MeasureTheory Set

open scoped NNReal ENNReal

namespace PathLaws

/-- The time integral of the nonnegative potential along a path. -/
noncomputable def potentialOccupation {E : Type*} {T : ℝ≥0}
    (V : E → ℝ≥0) (X : Iic T → E) : ℝ≥0∞ :=
  ∫⁻ u, (V (X u) : ℝ≥0∞) ∂occupationTimeMeasure T

end PathLaws

end
