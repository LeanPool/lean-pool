/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import LeanPool.TopologyByExample.Theorems.CountableExtent

/-!
# Particular point topologies

The *particular point topology* on a set with a chosen point `p` has as open sets the empty set
and the sets containing `p`. Writing `X` for the set of the other points, it is the closed extension
`TopologyByExample.ClosedExtension X` of the discrete space `X`: the new point is `p`, and a set is
open exactly when it is empty or contains `p`, since every trace on `X` is open.

This file proves what the family of particular point topologies needs, for `X` discrete and under
conditions on its size:

* if `X` is discrete with two points, the closed extension is not ultraconnected
  (`TopologyByExample.ClosedExtension.not_ultraconnectedSpace_of_discreteTopology`);
* if `X` is discrete and infinite, the closed extension is not limit point compact
  (`TopologyByExample.ClosedExtension.not_limitPointCompact_of_discreteTopology`);
* if `X` is discrete and uncountable, the closed extension is not Lindelöf
  (`TopologyByExample.ClosedExtension.not_lindelofSpace_of_discreteTopology`);
* two results about the family: the closed extension of a discrete space is compact if and only if
  `X` is finite, and each of its closed sets other than the whole space is a discrete subspace.

Hyperconnectedness and scatteredness need nothing new: they are instances of
`TopologyByExample.Operators.ClosedExtension`, for any `X` and for scattered `X` respectively.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample

open Set Filter Topology

namespace ClosedExtension

variable {X : Type*} [TopologicalSpace X]

/-! ### Particular point topologies: the closed extension of a discrete space -/

section Discrete

variable [DiscreteTopology X]

/-- If `X` is discrete with at least two points, its closed extension is not ultraconnected: two
distinct points `a`, `b` of `X` are closed in `X`, so their closures there are the disjoint sets
`{a}` and `{b}`. -/
theorem not_ultraconnectedSpace_of_discreteTopology [Nontrivial X] :
    ¬UltraconnectedSpace (ClosedExtension X) := by
  rw [ultraconnectedSpace_iff]
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨z, ha, hb⟩ := h.closure_inter_closure_nonempty a b
  rw [(isClosed_discrete ({a} : Set X)).closure_eq, mem_singleton_iff] at ha
  rw [(isClosed_discrete ({b} : Set X)).closure_eq, mem_singleton_iff] at hb
  exact hab (ha.symm.trans hb)

/-- In the closed extension of a discrete space, the set of points of `X` has no accumulation point:
the new point is isolated, and a point `x` of `X` has the neighbourhood `{x, p}`, whose only point
of `X` is `x`. -/
theorem not_accPt_range_some (z : ClosedExtension X) :
    ¬AccPt z (𝓟 (range (some : X → ClosedExtension X))) := by
  rw [accPt_iff_nhds]
  intro h
  cases z with
  | point =>
    obtain ⟨y, ⟨hy, -⟩, hne⟩ := h {point} (isOpen_singleton_point.mem_nhds rfl)
    exact hne hy
  | coe x =>
    have hU : IsOpen (insert point (some '' {x}) : Set (ClosedExtension X)) :=
      isOpen_insert_point_image (isOpen_discrete _)
    obtain ⟨y, ⟨hyU, x', rfl⟩, hne⟩ := h _ (hU.mem_nhds (mem_insert_of_mem _ ⟨x, rfl, rfl⟩))
    rcases hyU with hy | ⟨x'', rfl, hx⟩
    · exact some_ne_point x' hy
    · exact hne hx.symm

/-- If `X` is discrete and infinite, its closed extension is not limit point compact: the points of
`X` form an infinite set with no accumulation point. -/
theorem not_limitPointCompact_of_discreteTopology [Infinite X] :
    ¬∀ s : Set (ClosedExtension X), s.Infinite → ∃ x, AccPt x (𝓟 s) := fun h ↦ by
  obtain ⟨z, hz⟩ := h _ (infinite_range_of_injective some_injective)
  exact not_accPt_range_some z hz

/-- If `X` is discrete and uncountable, its closed extension is not Lindelöf: it would make `X`
Lindelöf, and an uncountable discrete space is not. -/
theorem not_lindelofSpace_of_discreteTopology [Uncountable X] :
    ¬LindelofSpace (ClosedExtension X) := by
  rw [lindelofSpace_iff]
  intro _
  exact not_countable (countable_of_countableExtent (X := X) countableExtent_of_lindelofSpace)

/-- The closed extension of a discrete space is compact if and only if the space is finite. -/
theorem compactSpace_iff_finite : CompactSpace (ClosedExtension X) ↔ Finite X := by
  rw [compactSpace_iff]
  exact ⟨fun _ ↦ finite_of_compact_of_discrete, fun _ ↦ inferInstance⟩

/-- In the closed extension of a discrete space, every closed set other than the whole space is a
discrete subspace: it misses the new point, and each of its points `x` is cut out of it by the open
set `{x, p}`. -/
theorem discreteTopology_of_isClosed {s : Set (ClosedExtension X)} (hs : IsClosed s)
    (hne : s ≠ univ) : DiscreteTopology s := by
  have hp : point ∉ s := fun h ↦ hne (eq_univ_of_isClosed_of_point_mem hs h)
  refine discreteTopology_iff_isOpen_singleton.2 fun ⟨z, hz⟩ ↦ ?_
  cases z with
  | point => exact (hp hz).elim
  | coe x =>
    refine ⟨insert point (some '' {x}), isOpen_insert_point_image (isOpen_discrete _), ?_⟩
    ext ⟨w, hw⟩
    simp only [image_singleton, mem_preimage, mem_insert_iff, mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · rintro (rfl | rfl)
      · exact (hp hw).elim
      · rfl
    · intro h
      exact Or.inr h

end Discrete

end ClosedExtension

end TopologyByExample
