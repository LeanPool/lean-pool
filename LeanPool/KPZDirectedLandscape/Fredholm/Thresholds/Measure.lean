/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measure on tagged threshold half-lines

The observation domain is the disjoint union of the open half-lines in
landscape.tex line 674, with the strict cutoff of equations (2.4) and (4.7)
in the Acta edition of MQR.
The subtype measure pushes forward to the restriction of counting times Lebesgue measure.
-/

public section

open MeasureTheory

namespace KPZDirectedLandscape.Fredholm

/-- The tagged observation heights strictly above their respective thresholds. -/
@[expose] def thresholdSet {m : ℕ} (b : Fin m → ℝ) : Set (Fin m × ℝ) :=
  {x | b x.1 < x.2}

/-- A point on one of the tagged open half-lines. -/
abbrev ThresholdPoint {m : ℕ} (b : Fin m → ℝ) := ↥(thresholdSet b)

/-- Counting times Lebesgue measure transported to the disjoint half-lines. -/
@[expose] noncomputable def thresholdMeasure {m : ℕ} (b : Fin m → ℝ) :
    Measure (ThresholdPoint b) :=
  (Measure.count.prod volume).comap Subtype.val

theorem measurableSet_thresholdSet {m : ℕ} (b : Fin m → ℝ) :
    MeasurableSet (thresholdSet b) :=
  measurableSet_lt ((Measurable.of_discrete : Measurable b).comp measurable_fst) measurable_snd

/-- The ambient observation measure is sigma-finite, including for no observations. -/
theorem sigmaFinite_fredholmMeasure {m : ℕ} (b : Fin m → ℝ) :
    SigmaFinite ((Measure.count.prod volume).restrict (thresholdSet b)) :=
  inferInstance

theorem map_thresholdMeasure {m : ℕ} (b : Fin m → ℝ) :
    (thresholdMeasure b).map Subtype.val = (Measure.count.prod volume).restrict (thresholdSet b) :=
  map_comap_subtype_coe (measurableSet_thresholdSet b) _

theorem sigmaFinite_thresholdMeasure {m : ℕ} (b : Fin m → ℝ) :
    SigmaFinite (thresholdMeasure b) := by
  apply SigmaFinite.of_map (thresholdMeasure b) measurable_subtype_coe.aemeasurable
  rw [map_thresholdMeasure]
  exact sigmaFinite_fredholmMeasure b

end KPZDirectedLandscape.Fredholm
