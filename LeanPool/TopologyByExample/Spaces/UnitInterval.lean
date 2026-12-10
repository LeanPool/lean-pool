/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-!
# The unit interval

Mathlib's `unitInterval` is the closed interval `[0, 1]` of the real line, with the subspace
topology. It is a compact metric space. It is convex, so any two of its points are joined by the
straight path between them, and the same holds inside each small ball about a point: the space is
path connected and locally path connected, hence connected and locally connected. Being connected
and having two points, it is not totally disconnected. It has as many points as the real line.

Every continuous map of the interval to itself has a fixed point (by the intermediate value
theorem).

## Main statements

* `TopologyByExample.UnitInterval.compactSpace`, `TopologyByExample.UnitInterval.metrizableSpace`:
  the interval is compact and metrizable.
* `TopologyByExample.UnitInterval.joined`: any two points are joined by a path.
* `TopologyByExample.UnitInterval.preconnectedSpace`: the interval is connected.
* `TopologyByExample.UnitInterval.locallyPathConnectedSpace`: the interval is locally path
  connected.
* `TopologyByExample.UnitInterval.not_totallyDisconnectedSpace`: the interval is not totally
  disconnected.
* `TopologyByExample.UnitInterval.infinite`, `TopologyByExample.UnitInterval.mk_eq_continuum`: the
  interval is infinite, of the cardinality of the continuum.
* `TopologyByExample.UnitInterval.not_countable_Ioo`: every nonempty open interval of `[0, 1]` is
  uncountable.
* `TopologyByExample.UnitInterval.exists_isFixedPt`: every continuous self-map has a fixed point.

## Tags

unit interval, compact, connected, path connected, locally path connected, fixed point

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace unitInterval

namespace TopologyByExample.UnitInterval

/-- The unit interval is compact. -/
theorem compactSpace : CompactSpace I := inferInstance

/-- The unit interval is metrizable. -/
theorem metrizableSpace : MetrizableSpace I := inferInstance

/-- The unit interval is path connected (in Mathlib's sense, which includes nonemptiness). -/
theorem pathConnectedSpace : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.1 <| by
    simpa using Convex.isPathConnected (convex_Icc (0 : ℝ) 1) (nonempty_Icc.2 zero_le_one)

/-- Any two points of the unit interval are joined by a path. -/
theorem joined (x y : I) : Joined x y := pathConnectedSpace.joined x y

/-- The unit interval is locally path connected: it is a convex subset of `ℝ`. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

/-- The unit interval is connected. -/
theorem connectedSpace : ConnectedSpace I := inferInstance

/-- The unit interval is preconnected (connected, in the sense that admits the empty space). -/
theorem preconnectedSpace : PreconnectedSpace I := inferInstance

/-- The unit interval is not totally disconnected: it is connected and has two points. -/
theorem not_totallyDisconnectedSpace : ¬TotallyDisconnectedSpace I := fun _ ↦
  not_subsingleton I subsingleton_of_preconnected_totallyDisconnected

/-- The unit interval has the cardinality of the continuum. -/
theorem mk_eq_continuum : Cardinal.mk I = Cardinal.continuum := Cardinal.mk_unitInterval

/-- The unit interval is infinite. -/
theorem infinite : Infinite I :=
  Cardinal.infinite_iff.2 (mk_eq_continuum ▸ Cardinal.aleph0_le_continuum)

/-- Every continuous map of the unit interval to itself has a fixed point. -/
theorem exists_isFixedPt {f : I → I} (hf : Continuous f) : ∃ x, Function.IsFixedPt f x := by
  obtain ⟨c, -, hc⟩ :=
    exists_mem_Icc_isFixedPt hf.continuousOn (zero_le_one' I) (nonneg' (t := f 0))
      (le_one' (t := f 1))
  exact ⟨c, hc⟩

/-- A nonempty open interval of `[0, 1]` is uncountable. -/
theorem not_countable_Ioo {x y : unitInterval} (h : x < y) :
    ¬(Ioo x y).Countable := by
  intro hc
  have hsub : Ioo (x : ℝ) y ⊆ Subtype.val '' Ioo x y := fun r hr ↦
    ⟨⟨r, (unitInterval.nonneg x).trans hr.1.le, hr.2.le.trans (unitInterval.le_one y)⟩, hr, rfl⟩
  have hcr := (hc.image Subtype.val).mono hsub
  have := Cardinal.mk_Ioo_real (show (x : ℝ) < y from h)
  rw [← Cardinal.le_aleph0_iff_set_countable] at hcr
  exact (this ▸ hcr).not_gt Cardinal.aleph0_lt_continuum

end TopologyByExample.UnitInterval
