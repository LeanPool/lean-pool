/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import LeanPool.TopologyByExample.Theorems.IndiscreteFactorArcs
public import LeanPool.TopologyByExample.Theorems.DispersionPoint

/-!
# Arc and biconnectedness obstructions for closed extensions

The new point is isolated and belongs to every nonempty open set. This excludes
arc connectedness and local arc connectedness whenever the original space is nonempty.
Biconnectedness of the extension descends to a preconnected original space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

private theorem not_arcConnectedSpace_of_isOpen_singleton {X : Type*} [TopologicalSpace X]
    [Nontrivial X] (p : X) (hp : IsOpen ({p} : Set X)) : ¬ArcConnectedSpace X := by
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := nontrivial_open_of_arcConnectedSpace hp (singleton_nonempty p)
  exact hab (ha.trans hb.symm)

namespace ClosedExtension

variable {X : Type*} [TopologicalSpace X]

/-- The closed extension of a nonempty space is not arc connected. -/
theorem not_arcConnectedSpace [Nonempty X] : ¬ArcConnectedSpace (ClosedExtension X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let : Nontrivial (ClosedExtension X) := ⟨⟨point, some x, point_ne_some x⟩⟩
  exact not_arcConnectedSpace_of_isOpen_singleton point isOpen_singleton_point

/-- The closed extension of a nonempty space is not locally arc connected. -/
theorem not_locallyArcConnectedSpace [Nonempty X] :
    ¬LocallyArcConnectedSpace (ClosedExtension X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V, hV, hxV, -, hA⟩ :=
    h.exists_open (some x) univ isOpen_univ (mem_univ _)
  have hpV : point ∈ V := point_mem_of_isOpen hV ⟨some x, hxV⟩
  let p : V := ⟨point, hpV⟩
  let : Nontrivial V := ⟨⟨p, ⟨some x, hxV⟩,
    fun he ↦ point_ne_some x (congrArg Subtype.val he)⟩⟩
  have hp : IsOpen ({p} : Set V) := by
    convert (isOpen_singleton_point (X := X)).preimage continuous_subtype_val using 1
    ext z
    simp [p, Subtype.ext_iff]
  exact not_arcConnectedSpace_of_isOpen_singleton p hp hA

/-- Failure of total path disconnectedness supplies the nonempty base needed to
exclude arcs in a closed extension. -/
theorem not_arcConnectedSpace_of_not_totallyPathDisconnected
    (hX : ¬TotallyPathDisconnectedSpace X) : ¬ArcConnectedSpace (ClosedExtension X) := by
  rcases isEmpty_or_nonempty X with h | h
  · let := h
    exact (hX inferInstance).elim
  · let := h
    exact not_arcConnectedSpace

/-- Failure of total path disconnectedness supplies the nonempty base needed to
exclude local arc connectedness in a closed extension. -/
theorem not_locallyArcConnectedSpace_of_not_totallyPathDisconnected
    (hX : ¬TotallyPathDisconnectedSpace X) : ¬LocallyArcConnectedSpace (ClosedExtension X) := by
  rcases isEmpty_or_nonempty X with h | h
  · let := h
    exact (hX inferInstance).elim
  · let := h
    exact not_locallyArcConnectedSpace

/-- A preconnected space whose closed extension is biconnected is biconnected. -/
theorem biconnectedSpace_of_closedExtension [PreconnectedSpace X]
    [BiconnectedSpace (ClosedExtension X)] : BiconnectedSpace X where
  partition_subsingleton s t hs _ht hd hu := by
    have hA : IsPreconnected (some '' s : Set (ClosedExtension X)) :=
      hs.image _ continuous_some.continuousOn
    have hB : IsPreconnected (insert point (some '' t) : Set (ClosedExtension X)) := by
      apply isPreconnected_singleton.subset_closure (singleton_subset_iff.mpr (mem_insert _ _))
      rw [closure_singleton_point]
      exact subset_univ _
    have hdis : Disjoint (some '' s : Set (ClosedExtension X)) (insert point (some '' t)) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨x, hx, rfl⟩ hz
      rcases hz with hz | ⟨y, hy, he⟩
      · exact some_ne_point x hz
      · exact Set.disjoint_left.mp hd hx (some_injective he ▸ hy)
    have hcover : (some '' s ∪ insert point (some '' t) : Set (ClosedExtension X)) = univ := by
      apply eq_univ_of_forall
      intro z
      induction z using ClosedExtension.rec with
      | point => exact Or.inr (mem_insert _ _)
      | coe x =>
        have hx : x ∈ s ∪ t := hu ▸ mem_univ x
        exact hx.elim (fun h ↦ Or.inl ⟨x, h, rfl⟩)
          (fun h ↦ Or.inr (mem_insert_of_mem _ ⟨x, h, rfl⟩))
    rcases BiconnectedSpace.partition_subsingleton _ _ hA hB hdis hcover with h | h
    · exact Or.inl fun x hx y hy ↦ some_injective (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
    · exact Or.inr fun x hx y hy ↦ some_injective
        (h (mem_insert_of_mem _ ⟨x, hx, rfl⟩) (mem_insert_of_mem _ ⟨y, hy, rfl⟩))

end ClosedExtension

end TopologyByExample
