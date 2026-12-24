/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Brownian increment path -/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal
universe u v

open Classical in
/-- Read the future Brownian increment path starting at time `r`. -/
def brownianIncrementPath : ℝ≥0 → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) :=
  fun r w => ⟨fun u => w (r + u) - w r, by fun_prop⟩

end PathLaws

end
