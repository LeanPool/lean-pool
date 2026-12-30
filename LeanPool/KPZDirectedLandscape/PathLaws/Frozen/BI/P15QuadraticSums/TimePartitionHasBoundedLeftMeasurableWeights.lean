/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P15QuadraticSums.TimePartition
public import Mathlib.Probability.Process.Filtration

/-! # Time partition has bounded left measurable weights -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The condition that the partition weights are bounded and measurable at their left times. -/
def TimePartition.HasBoundedLeftMeasurableWeights
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℝ≥0} (p : TimePartition T)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : Set.Iic T → Ω → ℝ) (C : ℝ) : Prop :=
  (∀ k : Fin p.count, Measurable[ℱ (p.point k.castSucc).val]
    (H (p.point k.castSucc))) ∧
  (∀ k : Fin p.count, ∀ᵐ ω ∂P, |H (p.point k.castSucc) ω| ≤ C)

end PathLaws

end
