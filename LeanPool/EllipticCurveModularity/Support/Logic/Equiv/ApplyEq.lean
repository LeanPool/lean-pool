/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Logic.Equiv.Defs

/-! Moving an equivalence from one side of an equation to the other. -/

public section

namespace Equiv

/-- Move an equivalence on the left-hand side to its inverse on the right. -/
theorem apply_eq_iff_eq_symm {α β : Type*} (e : α ≃ β) {x : α} {y : β} :
    e x = y ↔ x = e.symm y :=
  e.eq_symm_apply.symm

end Equiv
