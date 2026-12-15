/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Order.Basic

/-! # The deterministic initial orientation of a certification witness -/

@[expose] public section

namespace ART

/-- For a two-state comparison there is exactly one orientation whose
toggle does not decrease the value, choosing the unturned orientation on
equality. This is the initial-orientation rule in certification condition 3. -/
theorem exists_unique_nondecreasing_toggle_choice {α : Type*} [LinearOrder α] (f : Bool → α) :
    ∃! b : Bool, f b ≤ f (!b) ∧ (f b = f (!b) → b = false) := by
  by_cases h : f false ≤ f true
  · refine ⟨false, ⟨h, fun _ => rfl⟩, ?_⟩
    intro b hb
    cases b with
    | false => rfl
    | true =>
      have hback : f true ≤ f false := hb.1
      have himpossible : true = false := hb.2 (le_antisymm hback h)
      cases himpossible
  · have hlt : f true < f false := lt_of_not_ge h
    refine ⟨true, ⟨hlt.le, ?_⟩, ?_⟩
    · intro heq
      exact False.elim ((ne_of_lt hlt) heq)
    · intro b hb
      cases b with
      | false => exact False.elim (h hb.1)
      | true => rfl

end ART
