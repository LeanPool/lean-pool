/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgePath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Bridge measurability -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- The affine bridge map is Borel measurable on the full continuous-path carrier. -/
theorem measurable_brownianBridgePath :
    ∀ {s t : ℝ} (h : s < t) (y x : ℝ), Measurable (brownianBridgePath h y x) := by
  intro s t h y x
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun w : C(ℝ≥0, ℝ) =>
    w ⟨u.1 - s, sub_nonneg.mpr u.2.1⟩ -
      (u.1 - s) / (t - s) * w ⟨t - s, sub_nonneg.mpr h.le⟩ +
      y + (u.1 - s) / (t - s) * (x - y))
  fun_prop

end PathLaws
