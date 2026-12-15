/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.LSQuot8Blocks

/-! # Four divisor checks for the small large-sieve quotients -/

@[expose] public section

open Finset

namespace TernaryGoldbach.MinorArcs

/-- One group of divisors of `30030` in increasing order. -/
def baseDivisors15 : Finset ℕ := {6006, 10010, 15015, 30030}

theorem baseWalk15 : ∀ A ∈ baseDivisors15,
    walkB A (KQ A) (0.1768 * KQ A * FupA A) (WQ A) 0 0 blocksP = true := by
  decide +kernel

end TernaryGoldbach.MinorArcs
