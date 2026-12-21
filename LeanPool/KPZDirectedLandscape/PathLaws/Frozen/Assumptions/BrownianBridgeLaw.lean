/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgePath
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Brownian bridge law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- Push forward a Wiener law to bridges on `[s, t]` with the prescribed endpoints. -/
noncomputable def brownianBridgeLaw :
    ∀ {s t : ℝ}, s < t → ℝ → ℝ → ProbabilityMeasure C(ℝ≥0, ℝ) →
      ProbabilityMeasure C(↥(Set.Icc s t), ℝ) :=
  fun h y x W => W.map (brownianBridgePath h y x)

end PathLaws
