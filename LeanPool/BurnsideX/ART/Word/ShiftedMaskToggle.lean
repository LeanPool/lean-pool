/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.SymmDiff

/-! # A labelled toggle on an injectively reindexed shifted cube -/

@[expose] public section

namespace ART

open scoped symmDiff

/-- Adding a fresh source label toggles precisely its image, even when that
image is already present in the fixed base mask. -/
theorem toggle_shifted_image_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (base : Finset β)
    (T : Finset α) (i : α) (hi : i ∉ T) :
    (if f i ∈ base ∆ T.image f then (base ∆ T.image f).erase (f i)
      else insert (f i) (base ∆ T.image f)) = base ∆ (insert i T).image f := by
  have hnot : f i ∉ T.image f := by
    intro hmem
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    exact hi (hf hji ▸ hj)
  ext j
  by_cases hji : j = f i
  · subst j
    by_cases hb : f i ∈ base <;>
      simp [Finset.mem_symmDiff, Finset.image_insert, hnot, hb]
  · by_cases hb : f i ∈ base <;>
      simp [Finset.mem_symmDiff, Finset.image_insert, hnot, hb, hji]

end ART
