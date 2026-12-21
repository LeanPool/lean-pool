/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section3.Cut

/-! # Interior nonprincipal -/

@[expose] public section

namespace AEC
section

universe u

/-- An interior nonprincipal cut has both sides nonempty, no greatest lower point,
and no least upper point. -/
class Cut.IsInteriorNonprincipal {α : Type u} [LinearOrder α] (c : Cut α) : Prop where
  lower_nonempty : c.lower.Nonempty
  upper_nonempty : c.upper.Nonempty
  lower_no_greatest : ∀ a ∈ c.lower, ∃ b ∈ c.lower, a < b
  upper_no_least : ∀ b ∈ c.upper, ∃ a ∈ c.upper, a < b

end
end AEC
