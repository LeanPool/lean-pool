/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Theorems.SmallClasses

/-!
# Excluded point topologies

The *excluded point topology* on a set `X ∪ {p}` has as open sets the whole space and every set
not containing the excluded point `p`. It is the open extension of the discrete space `X`
(`TopologyByExample.OpenExtension X` with `[DiscreteTopology X]`), and this file proves what the
family of these spaces needs, for every discrete `X` or under conditions on its size.

Whatever `X` is, the space is compact and ultraconnected (instances of `OpenExtension`), and
Alexandrov (since a discrete space is). If `X` is nonempty it is almost discrete, and if `X` has at
least two points it is semiregular. (When `X` has one point the space is the Sierpiński space,
which is not semiregular: the closure of the isolated point is everything.)

## Main statements

* `TopologyByExample.OpenExtension.isOpen_iff_of_discrete`,
  `TopologyByExample.OpenExtension.isClosed_iff_of_discrete`: the open sets are the whole space
  and the sets missing the new point; the closed sets are the empty set and the sets containing it.
* `TopologyByExample.OpenExtension.closure_eq_insert_point`: the closure of a nonempty set is the
  set with the new point added.
* `TopologyByExample.OpenExtension.tendsto_nhds_some_iff`: a map converges along a filter to a
  point of `X` exactly when it eventually takes that value; so a sequence converges to a point
  exactly when the point is the new one or the sequence is eventually equal to it
  (`TopologyByExample.OpenExtension.tendsto_atTop_nhds_iff`).
* `TopologyByExample.OpenExtension.almostDiscreteSpace`,
  `TopologyByExample.OpenExtension.semiregularSpace`: the space is almost discrete if `X` is
  nonempty, and semiregular if `X` has two points.

## References

Steen and Seebach, *Counterexamples in Topology*, Examples 13–15.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-- An uncountable type has two distinct elements. -/
theorem nontrivial_of_uncountable (X : Type*) [Uncountable X] : Nontrivial X :=
  not_subsingleton_iff_nontrivial.1 fun _ ↦ not_countable (α := X) inferInstance

namespace OpenExtension

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- In the excluded point topology, a set is open if and only if it misses the new point or is the
whole space. -/
theorem isOpen_iff_of_discrete {s : Set (OpenExtension X)} :
    IsOpen s ↔ point ∉ s ∨ s = univ := by
  rw [isOpen_iff, ← imp_iff_not_or]
  exact and_iff_right (isOpen_discrete _)

/-- In the excluded point topology, a set is closed if and only if it is empty or contains the new
point. -/
theorem isClosed_iff_of_discrete {s : Set (OpenExtension X)} :
    IsClosed s ↔ s = ∅ ∨ point ∈ s := by
  rw [isClosed_iff, ← not_nonempty_iff_eq_empty, ← imp_iff_not_or]
  exact and_iff_right (isClosed_discrete _)

/-- In the excluded point topology, the closure of a nonempty set is the set with the new point
added. -/
theorem closure_eq_insert_point {s : Set (OpenExtension X)} (hs : s.Nonempty) :
    closure s = insert point s :=
  (closure_minimal (subset_insert _ _)
    (isClosed_iff_of_discrete.2 (Or.inr (mem_insert _ _)))).antisymm
    (insert_subset (point_mem_closure hs) subset_closure)

/-- In the excluded point topology, every point other than the new one is isolated. -/
theorem isOpen_singleton_some (x : X) : IsOpen ({(x : OpenExtension X)} : Set _) := by
  simpa using isOpen_image_some (X := X) (isOpen_discrete {x})

/-- In the excluded point topology, a map converges along a filter to a point other than the new
one exactly when it eventually takes that value. -/
theorem tendsto_nhds_some_iff {α : Type*} {f : Filter α} {u : α → OpenExtension X} {x : X} :
    Tendsto u f (𝓝 (x : OpenExtension X)) ↔ ∀ᶠ a in f, u a = x := by
  rw [nhds_some, nhds_discrete, map_pure, tendsto_pure]

/-- In the excluded point topology, a sequence converges to a point if and only if the point is the
new one or the sequence is eventually equal to it. -/
theorem tendsto_atTop_nhds_iff (u : ℕ → OpenExtension X) (z : OpenExtension X) :
    Tendsto u atTop (𝓝 z) ↔ z = point ∨ ∀ᶠ n in atTop, u n = z := by
  cases z with
  | point => exact iff_of_true (tendsto_nhds_point _ _) (Or.inl rfl)
  | coe x => rw [tendsto_nhds_some_iff, or_iff_right (some_ne_point x)]

/-- In the excluded point topology on a nonempty set, the new point is the only point that is not
isolated. -/
instance almostDiscreteSpace [Nonempty X] : AlmostDiscreteSpace (OpenExtension X) := by
  refine ⟨⟨point, fun h ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rcases isOpen_iff_of_discrete.1 h with h | h
    · exact h rfl
    · exact some_ne_point (Classical.arbitrary X)
        (mem_singleton_iff.1 (h ▸ mem_univ (some (Classical.arbitrary X))))
  · cases z with
    | point => exact absurd rfl hz
    | coe x => exact isOpen_singleton_some x

/-- In the excluded point topology on a set with two points, every point other than the new one is
regular open: the interior of its closure, which is the point with the new point added, is the
point itself. -/
theorem interior_closure_singleton_some [Nontrivial X] (x : X) :
    interior (closure ({(x : OpenExtension X)} : Set _)) = {(x : OpenExtension X)} := by
  rw [closure_eq_insert_point (singleton_nonempty _)]
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (subset_insert _ _) (isOpen_singleton_some x))
  obtain ⟨t, hts, ht, hzt⟩ := mem_interior.1 hz
  obtain ⟨y, hy⟩ := exists_ne x
  have hp : point ∉ t := fun hp ↦ by
    have := hts (eq_univ_of_isOpen_of_point_mem ht hp ▸ mem_univ (y : OpenExtension X))
    simp [hy] at this
  rcases hts hzt with rfl | h
  · exact absurd hzt hp
  · exact h

/-- The excluded point topology on a set with two points is semiregular: the whole space and the
points other than the new one are regular open, and they form a base. -/
instance semiregularSpace [Nontrivial X] : SemiregularSpace (OpenExtension X) := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun s hs ↦ hs ▸ isOpen_interior)
    fun z u hzu hu ↦ ?_⟩
  cases z with
  | point =>
    exact ⟨univ, by simp, mem_univ _, (eq_univ_of_isOpen_of_point_mem hu hzu).symm ▸ subset_rfl⟩
  | coe x =>
    exact ⟨_, interior_closure_singleton_some x, rfl, singleton_subset_iff.2 hzu⟩

end OpenExtension

end TopologyByExample
