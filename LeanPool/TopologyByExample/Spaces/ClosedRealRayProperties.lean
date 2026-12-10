/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ClosedRealRaySums
public import LeanPool.TopologyByExample.Spaces.HalfOpenInterval
public import LeanPool.TopologyByExample.Spaces.UnitInterval
public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Theorems.ConvexLocalArcs
public import LeanPool.TopologyByExample.Theorems.SumLocalArcs
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
import Mathlib.Topology.Compactness.LocallyCompact
import LeanPool.TopologyByExample.Theorems.Compactness
import LeanPool.TopologyByExample.Theorems.CompactnessVariants

/-!
# Properties of the closed-ray sums

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.ClosedRealRaySums

/-- The mixed sum is nonempty. -/
theorem nonempty_space : Nonempty Space := inferInstance

/-- The mixed sum is metrizable. -/
theorem metrizable_space : MetrizableSpace Space := inferInstance

/-- The mixed sum has a countable basis. -/
theorem secondCountable_space : SecondCountableTopology Space := inferInstance

/-- The mixed sum is sigma-compact and weakly locally compact. -/
theorem sigmaLocallyCompact_space : SigmaCompactSpace Space ∧ WeaklyLocallyCompactSpace Space := by
  let : LocallyCompactSpace Ray := isClosed_Ici.locallyCompactSpace
  exact ⟨inferInstance, inferInstance⟩

/-- The unbounded closed-ray component prevents compactness. -/
theorem not_compact_space : ¬CompactSpace Space := by
  intro h
  have : CompactSpace Ray := (compactSpace_sum_iff.mp h).2
  exact HalfOpenInterval.not_compactSpace HalfOpenInterval.homeomorphIci.symm.compactSpace

/-- The three components make the sum disconnected. -/
theorem not_preconnected_space : ¬PreconnectedSpace Space := not_preconnectedSpace_sum

/-- Convex interval components make the sum locally arc connected. -/
theorem locallyArcConnected_space : LocallyArcConnectedSpace Space := by
  have hr := locallyArcConnectedSpace_of_convex (convex_Ici (0 : ℝ))
  have hi := locallyArcConnectedSpace_unitInterval
  exact locallyArcConnectedSpace_sum_iff.mpr
    ⟨locallyArcConnectedSpace_sum_iff.mpr ⟨hr, hi⟩, hr⟩

/-- The compact interval component contains a nonconstant path. -/
theorem not_totallyPathDisconnected_space : ¬TotallyPathDisconnectedSpace Space := by
  intro h
  have : TotallyPathDisconnectedSpace unitInterval :=
    (totallyPathDisconnectedSpace_sum_iff.mp
      (totallyPathDisconnectedSpace_sum_iff.mp h).1).2
  have h01 := TotallyPathDisconnectedSpace.eq_of_joined (0 : unitInterval) 1
    (UnitInterval.joined 0 1)
  exact zero_ne_one h01

/-- The three interval components together have continuum cardinality. -/
theorem cardinality_space : CardinalityContinuum Space := by
  unfold CardinalityContinuum Space Ray
  simp only [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_Ici_real,
    Cardinal.mk_unitInterval, Cardinal.add_eq_self Cardinal.aleph0_le_continuum]

end TopologyByExample.ClosedRealRaySums
