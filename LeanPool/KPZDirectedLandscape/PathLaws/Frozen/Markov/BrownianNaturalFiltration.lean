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

/-! # Brownian natural filtration -/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal
universe u v

open Classical in
def brownianNaturalFiltration : Filtration ℝ≥0 (borel C(ℝ≥0, ℝ)) :=
  Filtration.natural (fun u (w : C(ℝ≥0, ℝ)) => w u)
    (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)

end PathLaws

end
