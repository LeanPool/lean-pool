/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalPolymerMoments.Definitions.Plane
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.MetricSpace.Bounded

/-! Locally finite positive Borel measures on locally compact second-countable Hausdorff spaces are
Radon measures and carry the vague topology. -/

public section

open MeasureTheory
open scoped CompactlySupported ENNReal

namespace Critical2DKPZ.RandomMeasure


/-- A measure is locally finite if the closed balls of integer radius about one point have
finite mass. -/
theorem locallyFinite_of_closedBall_mass {X : Type*} [MetricSpace X] [WeaklyLocallyCompactSpace X]
    [MeasurableSpace X] (μ : Measure X) (x : X)
    (finiteMass : ∀ n : ℕ, μ (Metric.closedBall x (n : ℝ)) < ∞) : IsLocallyFiniteMeasure μ := by
  let _ : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall x
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn.le))).trans_lt
      (finiteMass n)⟩
  infer_instance

/-- A locally finite positive measure, represented by its underlying measure and its
local-finiteness property. -/
abbrev PositiveRadonMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :=
  { μ : Measure X // IsLocallyFiniteMeasure μ }


/-- Positive locally finite Borel measures on the Euclidean plane. -/
abbrev PlaneRadonMeasure := PositiveRadonMeasure Critical2DKPZ.Plane

/-- Positive locally finite Borel measures on ordered pairs of Euclidean plane points. -/
abbrev PlanePairRadonMeasure :=
  PositiveRadonMeasure (Critical2DKPZ.Plane × Critical2DKPZ.Plane)

namespace PositiveRadonMeasure

/-- The underlying locally finite positive measure. -/
abbrev measure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : PositiveRadonMeasure X) : Measure X := μ.val


end PositiveRadonMeasure

end Critical2DKPZ.RandomMeasure

end
