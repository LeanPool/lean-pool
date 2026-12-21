/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Ordered potential occupation -/

@[expose] public section

open MeasureTheory Set

open scoped NNReal ENNReal

namespace PathLaws

/-- The integral of the product of potential values over ordered observation times. -/
noncomputable def orderedPotentialOccupation {E : Type*} {T : ℝ≥0}
    (V : E → ℝ≥0) (X : Iic T → E) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ u in {u : Fin n → Iic T | StrictMono u},
    ∏ i, (V (X (u i)) : ℝ≥0∞)
      ∂Measure.pi (fun _ : Fin n => occupationTimeMeasure T)

end PathLaws

end
