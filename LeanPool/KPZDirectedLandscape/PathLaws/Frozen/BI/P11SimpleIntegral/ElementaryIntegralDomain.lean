/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.TimeProbabilityMeasure
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementaryProcess
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Elementary integral domain -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The submodule of `L²` time-sample functions represented by predictable elementary processes. -/
noncomputable def elementaryIntegralDomain
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (P : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 (timeProbabilityMeasure T P)) :=
  (Submodule.span ℝ
    {f : Lp ℝ 2 (timeProbabilityMeasure T P) |
      ∃ H : PredictableElementary ℱ T P,
        ∀ᵐ z ∂timeProbabilityMeasure T P, f z = H.process z.1 z.2}).topologicalClosure

end PathLaws

end
