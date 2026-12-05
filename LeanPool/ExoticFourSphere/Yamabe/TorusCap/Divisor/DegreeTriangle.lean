/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

namespace OAI

/-! An unoriented triangle relation on absolute degrees. -/

set_option autoImplicit false

@[expose] public section

namespace Yamabe.TorusCap.Divisor

def DegreeTriangle (x y z : Option Nat) : Prop :=
  (x = none ∧ y = none ∧ z = none) ∨
  ∃ a b c : Nat, x = some a ∧ y = some b ∧ z = some c ∧
    (a = b + c ∨ b = c + a ∨ c = a + b)

end Yamabe.TorusCap.Divisor

end

end OAI
