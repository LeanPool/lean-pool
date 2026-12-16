/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.PrimitiveSum

/-! # Reduced Powers for the Beal formalization -/

@[expose] public section
namespace OAI.NumberTheory.Beal

/-- Primitive solutions excluded at signature `(i,j,k)` in all orders. -/
def Exclude (i j k : ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, ¬PrimitiveSum (a^i) (b^j) (c^k)

/-- An exponent is reduced if it is an odd prime or four. -/
def ReducedExponent (i : ℕ) : Prop := 3 ≤ i ∧ (i.Prime ∨ i = 4)

end OAI.NumberTheory.Beal
