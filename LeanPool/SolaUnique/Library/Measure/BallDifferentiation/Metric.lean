/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Sets.Opens

/-!
# Besicovitch differentiation of measures

This file proves `PLaplace.Radon.metric_closedBall_ratio`: on a second-countable Borel metric
space with the Besicovitch covering property, for locally finite measures `ν` and `m`, the
`ℝ≥0∞` closed-ball ratio `ν (closedBall x r) / m (closedBall x r)` tends to
`ν.rnDeriv m x` for `m`-almost every `x` as `r ↓ 0`.
-/

public section

open MeasureTheory Filter Topology Set

namespace PLaplace.Radon

/-- Besicovitch differentiation on a second-countable Borel metric space with the Besicovitch
covering property: the `ℝ≥0∞` closed-ball ratio `ν/m` tends to the Radon–Nikodym derivative
`m`-a.e. as `r ↓ 0` (Mathlib
`Besicovitch.ae_tendsto_rnDeriv`). -/
theorem metric_closedBall_ratio {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering Y]
    (ν m : Measure Y) [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂m, Tendsto (fun r : ℝ => ν (Metric.closedBall x r) / m (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 (ν.rnDeriv m x)) := by
  exact Besicovitch.ae_tendsto_rnDeriv ν m

end PLaplace.Radon

end
