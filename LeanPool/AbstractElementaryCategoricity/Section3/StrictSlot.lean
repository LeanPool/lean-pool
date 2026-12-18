/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Order.Basic

/-! # Strict slot -/

@[expose] public section

namespace AEC
section

universe u


/-- The strict slot of a cut `(A⁻, A⁺)` of a subset of `L`:
`{x ∈ L \ A : A⁻ < x < A⁺}`. -/
def strictSlot {α : Type u} [LinearOrder α] (lower upper : Set α) : Set α :=
  {x | x ∉ lower ∧ x ∉ upper ∧ (∀ a ∈ lower, a < x) ∧ (∀ b ∈ upper, x < b)}

end
end AEC
