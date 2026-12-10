/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.TopologyByExample.Theorems.Connectedness

/-!
# The real line

The real line `ℝ` with its Euclidean topology. Every value of the space's properties that is not
a consequence of others is a Mathlib instance: the line is completely metrizable, σ-compact,
weakly locally compact, noncompact, path connected and locally path connected.

Its own theory: the connected subsets of the line are exactly its order-convex subsets (the
intervals), so removing any point disconnects it; the line is not a countable union of nowhere
dense sets, and so it is uncountable; it is contractible.

## Main statements

* `TopologyByExample.RealLine.isCompletelyMetrizableSpace`,
  `TopologyByExample.RealLine.sigmaLocallyCompact`, `TopologyByExample.RealLine.not_compactSpace`,
  `TopologyByExample.RealLine.pathPreconnectedSpace`,
  `TopologyByExample.RealLine.locallyPathConnectedSpace`: the values.
* `TopologyByExample.RealLine.isPreconnected_iff_ordConnected`: a subset of the line is
  preconnected if and only if it is order-convex.
* `TopologyByExample.RealLine.not_isPreconnected_compl_singleton`: removing a point disconnects
  the line.
* `TopologyByExample.RealLine.not_isMeagre_univ`: the line is not meagre in itself.
* `TopologyByExample.RealLine.univ_ne_iUnion_isNowhereDense`,
  `TopologyByExample.RealLine.not_countable`: the line is not a countable union of nowhere dense
  sets, and it is uncountable.
* `TopologyByExample.RealLine.contractibleSpace`: the line is contractible.

## Tags

real line, Euclidean topology, interval, Baire category, contractible

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

namespace RealLine

/-! ### Values -/

/-- The real line is completely metrizable: its usual metric is complete. -/
theorem isCompletelyMetrizableSpace : IsCompletelyMetrizableSpace ℝ := inferInstance

/-- The real line is σ-locally compact: σ-compact (the union of the intervals `[-n, n]`) and
weakly locally compact (every point has the compact neighbourhood `[x - 1, x + 1]`). -/
theorem sigmaLocallyCompact : SigmaCompactSpace ℝ ∧ WeaklyLocallyCompactSpace ℝ :=
  ⟨inferInstance, inferInstance⟩

/-- The real line is not compact. -/
theorem not_compactSpace : ¬CompactSpace ℝ := not_compactSpace_iff.2 inferInstance

/-- Any two points of the real line are joined by a path. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace ℝ := inferInstance

/-- The real line is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace ℝ := inferInstance

/-- The real line is nonempty. -/
theorem nonempty : Nonempty ℝ := inferInstance

/-! ### Results -/

/-- A subset of the real line is preconnected if and only if it contains every point between any
two of its points. -/
theorem isPreconnected_iff_ordConnected {s : Set ℝ} : IsPreconnected s ↔ OrdConnected s :=
  _root_.isPreconnected_iff_ordConnected

/-- Removing a point from the real line leaves a set that is not preconnected: `a - 1` and
`a + 1` lie in it and `a` does not. -/
theorem not_isPreconnected_compl_singleton (a : ℝ) : ¬IsPreconnected ({a}ᶜ : Set ℝ) := by
  rw [isPreconnected_iff_ordConnected]
  intro h
  have := h.out (show a - 1 ∈ ({a}ᶜ : Set ℝ) by simp) (show a + 1 ∈ ({a}ᶜ : Set ℝ) by simp)
    ⟨by linarith, by linarith⟩
  simp at this

/-- The real line is not meagre in itself. -/
theorem not_isMeagre_univ : ¬IsMeagre (univ : Set ℝ) :=
  not_isMeagre_of_isOpen isOpen_univ univ_nonempty

/-- The real line is not the union of countably many nowhere dense sets. -/
theorem univ_ne_iUnion_isNowhereDense (f : ℕ → Set ℝ) (hf : ∀ n, IsNowhereDense (f n)) :
    ⋃ n, f n ≠ univ := fun h ↦
  not_isMeagre_univ <| by
    rw [← h]
    exact isMeagre_iUnion fun n ↦ (hf n).isMeagre

/-- The real line is uncountable. -/
theorem not_countable : ¬(univ : Set ℝ).Countable := fun hc ↦
  not_isMeagre_univ <| by
    rw [← biUnion_of_singleton (univ : Set ℝ)]
    exact isMeagre_biUnion hc fun x _ ↦
      (isClosed_singleton.isNowhereDense_iff.2 (interior_singleton x)).isMeagre

/-- The real line is contractible. -/
theorem contractibleSpace : ContractibleSpace ℝ := inferInstance

end RealLine

end TopologyByExample
