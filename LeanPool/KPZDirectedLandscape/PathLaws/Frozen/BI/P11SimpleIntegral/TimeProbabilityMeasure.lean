/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Time probability measure -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The product measure of Lebesgue time restricted to the horizon and the sample measure. -/
noncomputable def timeProbabilityMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (T : ℝ≥0) (P : Measure Ω) :
    Measure (ℝ≥0 × Ω) :=
  (Measure.map Real.toNNReal
    (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))).prod P

end PathLaws

end
