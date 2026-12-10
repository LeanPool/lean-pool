/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DispersionPoint

/-!
# Countable dispersion sets

A countable dispersion set is a countable set whose complement is totally
disconnected. The ambient space is not required to be connected, and the set
is not required to be closed or nonempty.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- A space has a countable dispersion set if deleting a countable set leaves
a totally disconnected subspace. No connectedness or closedness is required. -/
class HasCountableDispersionSet (X : Type*) [TopologicalSpace X] : Prop where
  /-- A countable set with totally disconnected complement. -/
  exists_set : ∃ D : Set X, D.Countable ∧ IsTotallyDisconnected Dᶜ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The empty set is a dispersion set in every totally disconnected space. -/
instance (priority := 100) HasCountableDispersionSet.of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] : HasCountableDispersionSet X where
  exists_set := ⟨∅, countable_empty, by
    simpa using TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := X)⟩

/-- A countable space is its own countable dispersion set. -/
instance (priority := 100) HasCountableDispersionSet.of_countable [Countable X] :
    HasCountableDispersionSet X where
  exists_set := ⟨univ, to_countable _, by simpa using isTotallyDisconnected_empty (α := X)⟩

/-- A singleton dispersion set witnesses the countable-dispersion property. -/
instance (priority := 100) HasDispersionPoint.hasCountableDispersionSet [HasDispersionPoint X] :
    HasCountableDispersionSet X where
  exists_set := by
    obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
    exact ⟨{p}, countable_singleton p, hp⟩

/-- A homeomorphism transports a countable dispersion set. -/
theorem hasCountableDispersionSet_of_homeomorph (e : X ≃ₜ Y)
    (h : HasCountableDispersionSet X) : HasCountableDispersionSet Y := by
  obtain ⟨D, hDc, hDt⟩ := h.exists_set
  refine ⟨e '' D, hDc.image _, ?_⟩
  have he : e '' Dᶜ = (e '' D)ᶜ := by
    simp only [e.image_eq_preimage_symm, preimage_compl]
  rw [← he]
  exact e.isEmbedding.isTotallyDisconnected_image.mpr hDt

/-- Having a countable dispersion set is invariant under homeomorphisms. -/
theorem Homeomorph.hasCountableDispersionSet_iff (e : X ≃ₜ Y) :
    HasCountableDispersionSet X ↔ HasCountableDispersionSet Y :=
  ⟨hasCountableDispersionSet_of_homeomorph e, hasCountableDispersionSet_of_homeomorph e.symm⟩

end TopologyByExample
