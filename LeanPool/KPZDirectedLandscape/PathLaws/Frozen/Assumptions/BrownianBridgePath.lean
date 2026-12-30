/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Brownian bridge path -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- Center a Wiener path on the interval and add the affine interpolation of the endpoints. -/
noncomputable def brownianBridgePath :
    ∀ {s t : ℝ}, s < t → ℝ → ℝ → C(ℝ≥0, ℝ) → C(↥(Set.Icc s t), ℝ) :=
  fun {s t} h y x w =>
    let duration : ℝ≥0 := ⟨t - s, sub_nonneg.mpr h.le⟩
    let elapsed : C(↥(Set.Icc s t), ℝ≥0) :=
      ⟨fun u => ⟨u.val - s, sub_nonneg.mpr u.property.1⟩,
        (continuous_subtypeVal.sub continuous_const).nnRealMk fun u => sub_nonneg.mpr u.property.1⟩
    ⟨fun u => w (elapsed u) - (u.val - s) / (t - s) * w duration +
        y + (u.val - s) / (t - s) * (x - y), by fun_prop⟩

end PathLaws
