/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Infinitude
public import Mathlib.GroupTheory.PresentedGroup

/-! # Infinitude of free Burnside groups at odd exponents at least 491 -/

public section

namespace BurnsideX

/-- The quotient of the free group on at least two generators by all
`n`-th powers is infinite for every odd exponent at least 491. -/
theorem freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) :=
  BurnsideX.Proof.freeBurnside_infinite m n hm hn hbound

end BurnsideX
