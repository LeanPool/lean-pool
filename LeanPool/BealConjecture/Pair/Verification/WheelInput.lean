/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Ranges

/-! # Wheel-sieve certificate inputs -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-- The wheel check for the progression starting at the given offset. -/
@[expose] public noncomputable def wheelTest (start : Nat) : Bool :=
  (exps 7 103).all fun k =>
    (2 ^ 99).ble ((2 ^ 15) ^ k) &&
      scan (fun z => Wheel.check (z ^ k)) k (2 ^ 99) (2 ^ 8) 15 (start + 1)

end OAI.NumberTheory.Beal.Pair.Ranges
