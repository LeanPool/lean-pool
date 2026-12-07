/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactBernoulliNormality
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Countably many positive-mass metric spheres

The formalization chooses continuity balls by avoiding the countably many
radii whose spheres have positive measure.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory

/-- Only countably many spheres around a fixed center have positive probability. -/
theorem countable_positive_sphere_radii
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (x : X) :
    Set.Countable {r : ℝ | 0 < P (Metric.sphere x r)} := by
  have hdist : Measurable (fun y : X => dist y x) :=
    (continuous_id.dist continuous_const).measurable
  change Set.Countable {r : ℝ | 0 < P {y : X | dist y x = r}}
  exact Measure.countable_meas_level_set_pos (μ := P) hdist

end Agafonov.Kamae1973
