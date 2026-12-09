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
def baseDivisors12 : Finset ℕ := {910, 1001, 1155, 1365}

theorem baseWalk12 : ∀ A ∈ baseDivisors12,
    walkB A (KQ A) (0.1768 * KQ A * FupA A) (WQ A) 0 0 blocksP = true := by
  decide +kernel

end TernaryGoldbach.MinorArcs
