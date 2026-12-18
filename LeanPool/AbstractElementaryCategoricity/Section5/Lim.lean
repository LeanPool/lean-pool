/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Cardinal.Order

/-! # Lim -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- Advance notation of §5.2. For a class `A` of cardinals,
`Lim(A) = {μ : sup(A ∩ μ) = μ > 0}`. -/
def Lim (A : Set Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | sSup (A ∩ Set.Iio μ) = μ ∧ 0 < μ}

end
end AEC
