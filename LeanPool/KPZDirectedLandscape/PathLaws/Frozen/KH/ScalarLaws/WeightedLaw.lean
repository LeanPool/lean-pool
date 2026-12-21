/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Weighted law -/

@[expose] public section

open MeasureTheory Set ENNReal NNReal

namespace PathLaws

/-- The law of `X` obtained by weighting the sample measure with `w`. -/
noncomputable def weightedLaw {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (_hX : AEMeasurable X P) (_hw : AEMeasurable w P) : Measure S :=
  (P.withDensity (fun ω => (w ω : ℝ≥0∞))).map X

end PathLaws

end
