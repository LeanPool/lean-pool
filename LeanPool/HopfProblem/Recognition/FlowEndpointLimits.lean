/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Dynamics.Flow
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.CuspFibre.CoordinateProjection

/-!
# Level crossings from the two endpoint limits of a flow
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix NNReal Pointwise RealInnerProductSpace

namespace Mathoverflow1973

public theorem Degree.FlowCancellation.exists_level_crossing_of_endpoint_limits {X : Type*}
    [TopologicalSpace X] (F : Flow ℝ X) {f : X → ℝ} (hf : Continuous f) {x p q : X}
    (hp : Filter.Tendsto (fun t => F t x) Filter.atBot (𝓝 p))
    (hq : Filter.Tendsto (fun t => F t x) Filter.atTop (𝓝 q)) {c : ℝ} (hpc : c < f p)
    (hqc : f q < c) : ∃ t, f (F t x) = c := by
  have htop : Filter.Tendsto (fun t => f (F t x)) Filter.atTop (𝓝 (f q)) :=
    hf.continuousAt.tendsto.comp hq
  have hbot : Filter.Tendsto (fun t => f (F t x)) Filter.atBot (𝓝 (f p)) :=
    hf.continuousAt.tendsto.comp hp
  obtain ⟨s, hs⟩ := (htop.eventually (eventually_lt_nhds hqc)).exists
  obtain ⟨t, ht⟩ := (hbot.eventually (eventually_gt_nhds hpc)).exists
  exact
    mem_range_of_exists_le_of_exists_ge (hf.comp (F.continuous continuous_id continuous_const))
      ⟨s, hs.le⟩ ⟨t, ht.le⟩

end Mathoverflow1973
