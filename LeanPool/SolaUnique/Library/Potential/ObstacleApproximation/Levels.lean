/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Charged level sets are countable

For an s-finite measure `m` on a measurable space `Y` and a measurable real function `g`, only
countably many level sets `{y | g y = t}` carry positive `m`-mass. This is Mathlib's
`MeasureTheory.Measure.countable_meas_level_set_pos` at the value type `ℝ`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported

namespace PLaplace

/-- Mathlib's `MeasureTheory.Measure.countable_meas_level_set_pos` at real values: for an
s-finite measure `m` and a measurable real `g`, only countably many level sets of `g` have
positive mass. -/
theorem countable_charged_levels {Y : Type*} [MeasurableSpace Y] (m : Measure Y) [SFinite m]
    (g : Y → ℝ) (hg : Measurable g) : Set.Countable {t : ℝ | 0 < m {y | g y = t}} := by
  exact MeasureTheory.Measure.countable_meas_level_set_pos hg

end PLaplace

end
