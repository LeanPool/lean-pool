/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Topology.Order
import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.Hausdorff
import LeanPool.TopologyByExample.Theorems.Category
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# The Sierpiński space is not Hausdorff

Mathlib's Sierpiński space is `Prop` with the topology `sierpinskiSpace`, whose open sets are
`∅`, `{True}` and `Set.univ`. The only neighbourhood of `False` is the whole space, so `False` and
`True` cannot be separated by disjoint open sets.

Its countability properties (it is finite, so second countable) are found by instance search.

## Separation axioms

* `TopologyByExample.Sierpinski.t0Space`: the Sierpiński space is T₀.
* `TopologyByExample.Sierpinski.not_t1Space`: the Sierpiński space is not T₁.

## Connectedness

Every point lies in the closure of `True`, so the space is path connected and locally path
connected (`TopologyByExample.Sierpinski.pathPreconnectedSpace`,
`TopologyByExample.Sierpinski.locallyPathConnectedSpace`).

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Filter Topology

namespace TopologyByExample.Sierpinski

/-- The Sierpiński space `Prop` is not Hausdorff. -/
theorem not_t2Space : ¬T2Space Prop := by
  intro _
  have := (disjoint_nhds_nhds (X := Prop)).2 true_ne_false
  rw [nhds_true, nhds_false, disjoint_top] at this
  exact (pure_neBot (α := Prop)).ne this

/-! ### Separation axioms -/

/-- The Sierpiński space is T₀ (Mathlib: its topology is the upper topology of the order on
`Prop`). -/
theorem t0Space : T0Space Prop := inferInstance

/-- The Sierpiński space is not T₁: the only neighbourhood of `False` is the whole space, so
`True` specializes to `False`. -/
theorem not_t1Space : ¬T1Space Prop := fun _ ↦
  true_ne_false (specializes_iff_nhds.2 (nhds_false ▸ le_top : 𝓝 True ≤ 𝓝 False)).eq

/-! ### Connectedness -/

/-- Every point of the Sierpiński space `Prop` lies in the closure of `True`. -/
theorem true_specializes (p : Prop) : True ⤳ p := by
  rcases Classical.propComplete p with rfl | rfl
  · exact specializes_rfl
  · rw [specializes_iff_nhds, nhds_false]
    exact le_top

/-- The Sierpiński space is path connected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace Prop :=
  pathPreconnectedSpace_of_forall_specializes True true_specializes

/-- The Sierpiński space is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace Prop :=
  locallyPathConnectedSpace_of_forall_specializes True true_specializes

end TopologyByExample.Sierpinski

namespace TopologyByExample

open Set Filter Topology TopologicalSpace

/-! ### Further properties -/

namespace Sierpinski

/-- The Sierpiński space is hyperconnected: its open point `True` lies in every nonempty open
set. -/
theorem preirreducibleSpace : PreirreducibleSpace Prop :=
  preirreducibleSpace_of_forall_specializes True true_specializes

end Sierpinski

end TopologyByExample
