/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Is continuous adapted on -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- Adaptedness and almost-sure path continuity on the specified finite horizon. -/
def IsContinuousAdaptedOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ u : Set.Iic T, Measurable[ℱ u.val] (H u.val)) ∧
    (∀ᵐ ω ∂P, Continuous (fun u : Set.Iic T => H u.val ω))

end PathLaws

end
