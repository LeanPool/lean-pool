/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Real.Sqrt

/-! # Scaled path law -/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped NNReal

noncomputable def scaledPathLaw
    (v : ℝ≥0) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    ProbabilityMeasure C(ℝ≥0, ℝ) :=
  W.map (fun w => Real.sqrt (v : ℝ) • w)

end PathLaws

end
