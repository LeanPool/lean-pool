/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section3.InteriorNonprincipal
public import LeanPool.AbstractElementaryCategoricity.Section3.OrderCharacter

/-! # Balanced -/

@[expose] public section

namespace AEC
section

universe u


open Cardinal

/-- A cut is balanced when its two characters agree: `cf(L⁻) = ci(L⁺)`. -/
class Cut.IsBalanced {α : Type u} [LinearOrder α] (c : Cut α) : Prop where
  characters : setCofinality c.lower = setCoinitiality c.upper

end
end AEC
