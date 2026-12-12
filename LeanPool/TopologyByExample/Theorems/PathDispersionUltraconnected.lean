/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PathDispersion

/-!
# Hyperconnected or ultraconnected path-connected spaces with a dispersion point

Every path-connected space with a dispersion point is either hyperconnected or ultraconnected.
Consequently, failure of hyperconnectedness forces ultraconnectedness in a path-connected space
with a dispersion point.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- If a point specializes to every point of `X`, then `X` is hyperconnected. -/
theorem preirreducibleSpace_of_forall_specializes (p : X) (hp : ∀ q : X, p ⤳ q) :
    PreirreducibleSpace X := by
  refine ⟨fun u v hu hv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦ ?_⟩
  exact ⟨p, mem_univ p, (hp x).mem_open hu hxu, (hp y).mem_open hv hyv⟩

/-- A path-connected space with a dispersion point is hyperconnected or ultraconnected. -/
theorem preirreducibleSpace_or_ultraconnectedSpace_of_hasDispersionPoint
    [PathPreconnectedSpace X] [HasDispersionPoint X] :
    PreirreducibleSpace X ∨ UltraconnectedSpace X := by
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  rcases dispersion_specialization_dichotomy hp with h | h
  · exact Or.inl (preirreducibleSpace_of_forall_specializes p h)
  · exact Or.inr ⟨fun x y ↦ ⟨p, specializes_iff_mem_closure.mp (h x),
      specializes_iff_mem_closure.mp (h y)⟩⟩

/-- Failure of hyperconnectedness forces ultraconnectedness in a path-connected space with a
dispersion point. -/
theorem ultraconnectedSpace_of_path_dispersion_not_preirreducible
    [PathPreconnectedSpace X] [HasDispersionPoint X] (h : ¬ PreirreducibleSpace X) :
    UltraconnectedSpace X :=
  preirreducibleSpace_or_ultraconnectedSpace_of_hasDispersionPoint.resolve_left h

end TopologyByExample
