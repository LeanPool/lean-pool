/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementary

/-! # Predictable elementary process -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- Evaluate the predictable step process by summing its weighted interval indicators. -/
noncomputable def PredictableElementary.process
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    (H : PredictableElementary ℱ T P) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, if (H.left k).val < u ∧ u ≤ (H.right k).val then H.coeff k ω else 0

end PathLaws

end
