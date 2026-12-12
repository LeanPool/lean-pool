/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-! The multi-index factorial `α!`. -/

@[expose] public section

namespace AVRegularity

/-- `α! = α₀! α₁!`, as a real number. -/
def multiIndexFactorial (α : Fin 2 → ℕ) : ℝ :=
  ∏ k, ((α k).factorial : ℝ)

end AVRegularity
