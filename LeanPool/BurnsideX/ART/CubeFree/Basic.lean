/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Basic

/-!
# CubeFree: Basic

Part of the ART formalization. See `Infinitude.md` for proof structure
and source correspondence.
-/

@[expose] public section

namespace ART

/-- a raw word contains no nonempty word repeated three
times as a contiguous subword. It uses the literal list-infix predicate directly. -/
def IsCubeFree {α : Type*} : List α → Prop := fun w =>
    ∀ B : List α, B ≠ [] → ¬(List.replicate 3 B).flatten <:+: w

/-- the literal forbidden-cube characterization. -/
theorem isCubeFree_iff {α : Type*} (w : List α) :
    IsCubeFree w ↔ ∀ B : List α, B ≠ [] → ¬(List.replicate 3 B).flatten <:+: w := by
  rfl

/-- An injective alphabet change preserves cube-freeness, by pulling any
purported cube back through the list map and the forbidden-cube criterion. -/
theorem IsCubeFree.map {α β : Type*} {w : List α} (hw : IsCubeFree w)
    {f : α → β} (hf : Function.Injective f) : IsCubeFree (w.map f) := by
  apply (isCubeFree_iff (w.map f)).mpr
  intro B hB hcube
  obtain ⟨T, hT, hmap⟩ := List.infix_map_iff.mp hcube
  let C := T.take B.length
  have hCmap : C.map f = B := by
    change (T.take B.length).map f = B
    rw [List.map_take, ← hmap]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    exact List.take_left
  have hCne : C ≠ [] := by
    intro hnil
    rw [hnil, List.map_nil] at hCmap
    exact hB hCmap.symm
  have hTcube : T = (List.replicate 3 C).flatten := by
    apply List.map_injective_iff.mpr hf
    rw [← hmap, List.map_flatten, List.map_replicate, hCmap]
  exact (isCubeFree_iff w).mp hw C hCne (hTcube ▸ hT)

/-- The empty word contains no nonempty cube, by the infix length bound. -/
theorem IsCubeFree.nil {α : Type*} : IsCubeFree ([] : List α) := by
  apply (isCubeFree_iff []).mpr
  intro B hB hsub
  have hpos := List.length_pos_iff.mpr hB
  have hlen := hsub.length_le
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.length_append, List.length_nil] at hlen
  omega

/-- A one-letter word contains no nonempty cube, whose length is at least three. -/
theorem IsCubeFree.singleton {α : Type*} (a : α) : IsCubeFree [a] := by
  apply (isCubeFree_iff [a]).mpr
  intro B hB hsub
  have hpos := List.length_pos_iff.mpr hB
  have hlen := hsub.length_le
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.length_append, List.length_cons, List.length_nil] at hlen
  omega

end ART
