/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Fourier.AddCircle

/-! # Normalized Haar volume for fixed-cell torus coordinates -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace C181Broader.UnitCircleHaar

/-- The fixed-cell angular coordinates use normalized Haar volume. -/
scoped instance measureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

scoped instance probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

scoped instance invariant : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

end C181Broader.UnitCircleHaar
