/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Order.Basic

/-! # Order equality diagram -/

@[expose] public section

namespace AEC
section

universe u


/-- Two indexed sequences have the same order/equality diagram when equality and
strict order agree on every pair of indices. -/
def SameOrderDiagram {ι α β : Type u} [LinearOrder α] [LinearOrder β]
    (xs : ι → α) (ys : ι → β) : Prop :=
  (∀ i j, xs i = xs j ↔ ys i = ys j) ∧ (∀ i j, xs i < xs j ↔ ys i < ys j)

end
end AEC
