/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Algebra.Order.Field.Rat

/-! # Two actual minimizing decisions with common scalar profiles -/

@[expose] public section

namespace ART

/-- The two actual side certificates determine the Boolean decisions,
with a side exchange precisely when the base label was processed. -/
theorem bool_decisions_of_side_membership
    (b other : Bool) (flipped P Q : Prop) [Decidable flipped]
    (hb : b = false ↔ P) (hother : other = false ↔ Q)
    (hmatch : P ↔ if flipped then ¬Q else Q) :
    b = if flipped then !other else other := by
  by_cases hf : flipped
  · simp only [hf, ↓reduceIte] at hmatch ⊢
    cases b <;> cases other <;> simp_all
  · simp only [hf, ↓reduceIte] at hmatch ⊢
    cases b <;> cases other <;> simp_all

/-- Common minimum values force agreement in the strict cases. Agreement
when the two values tie must be proved separately from the physical frames. -/
theorem bool_winner_agreement_of_matching_profiles
    (c d : Bool → ℚ) (b other : Bool)
    (hmatch : ∀ own, c own = d own)
    (hwin : c b ≤ c (!b)) (hother : d other ≤ d (!other))
    (htie : c false = c true → b = other) : b = other := by
  have hother' : c other ≤ c (!other) := by
    rw [hmatch other, hmatch (!other)]
    exact hother
  cases b <;> cases other
  · rfl
  · exact htie (le_antisymm hwin hother')
  · exact htie (le_antisymm hother' hwin)
  · rfl

end ART
