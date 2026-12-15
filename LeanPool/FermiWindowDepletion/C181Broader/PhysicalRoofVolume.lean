/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Haar volume in product roof coordinates -/

public section

open MeasureTheory

namespace C181Broader

/-- The spatial-coordinate volume and vertical Lebesgue measure give the roof's Haar volume. -/
theorem physicalRoofVolume_isAddHaarMeasure (d : ℕ) :
    (volume : Measure ((Fin d → ℝ) × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

end C181Broader
