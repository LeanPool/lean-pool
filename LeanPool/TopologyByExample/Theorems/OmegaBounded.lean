/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Compact

/-!
# ω-bounded spaces

A topological space `X` is *ω-bounded* if the closure of every countable subset of `X` is
compact. Mathlib has no name for this property, and we do not introduce one: following the
project's content, we state it as `∀ s : Set X, s.Countable → IsCompact (closure s)`.

## Main statements

* `TopologyByExample.countablyCompactSpace_of_omegaBounded`: an ω-bounded space is countably
  compact.
* `TopologyByExample.omegaBounded_pi`: a product of ω-bounded spaces, over any index type, is
  ω-bounded; `TopologyByExample.omegaBounded_pi_nat` is the case of a countable power `ℕ → X`.
* `TopologyByExample.omegaBounded_of_countable_bddAbove`: a linear order with the order topology
  in which closed intervals are compact, with a least element, is ω-bounded as soon as every
  countable set is bounded above.

(`TopologyByExample.compactSpace_of_separableSpace_of_omegaBounded`, in
`TopologyByExample.Theorems.Compactness`, is the remaining fact: a separable ω-bounded space is
compact.)

## Tags

ω-bounded, countably compact, product, order topology

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Filter Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- An ω-bounded space is countably compact: the closure of the range of a sequence is compact,
so the sequence has a cluster point in it. -/
theorem countablyCompactSpace_of_omegaBounded
    (h : ∀ s : Set X, s.Countable → IsCompact (closure s)) : CountablyCompactSpace X := by
  refine ⟨isCountablyCompact_iff_seq_clusterPt.2 fun x _ ↦ ?_⟩
  obtain ⟨a, -, ha⟩ := h _ (countable_range x) (f := map x atTop)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun n ↦
      show x n ∈ closure (range x) from subset_closure (mem_range_self n))))
  exact ⟨a, mem_univ a, ha⟩

/-- A product of ω-bounded spaces is ω-bounded: the closure of a countable set `s` lies in the
product of the closures of its projections, which is compact by Tychonoff's theorem. -/
theorem omegaBounded_pi {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (h : ∀ i, ∀ s : Set (Y i), s.Countable → IsCompact (closure s)) :
    ∀ s : Set (∀ i, Y i), s.Countable → IsCompact (closure s) := fun _ hs ↦
  (isCompact_univ_pi fun i ↦ h i _ (hs.image (Function.eval i))).of_isClosed_subset
    isClosed_closure <| closure_minimal
      (fun _ hx i _ ↦ subset_closure (mem_image_of_mem (Function.eval i) hx))
      (isClosed_set_pi fun _ _ ↦ isClosed_closure)

/-- A countable power of an ω-bounded space is ω-bounded. -/
theorem omegaBounded_pi_nat (h : ∀ s : Set X, s.Countable → IsCompact (closure s)) :
    ∀ s : Set (ℕ → X), s.Countable → IsCompact (closure s) :=
  omegaBounded_pi fun _ ↦ h

/-- A linear order with the order topology (more generally, with closed rays `Set.Iic b`), with a
least element and compact closed intervals, in which every countable set is bounded above, is
ω-bounded: the closure of a countable set bounded above by `b` is a closed subset of the
compact interval `[⊥, b]`. -/
theorem omegaBounded_of_countable_bddAbove {α : Type*} [LinearOrder α] [OrderBot α]
    [TopologicalSpace α] [ClosedIicTopology α] [CompactIccSpace α]
    (h : ∀ s : Set α, s.Countable → BddAbove s) :
    ∀ s : Set α, s.Countable → IsCompact (closure s) := fun s hs ↦ by
  obtain ⟨b, hb⟩ := h s hs
  exact (Icc_bot (a := b) ▸ isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal hb isClosed_Iic)

end TopologyByExample
