/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChecker

/-!
# Kernel replay of a segment of the prime-counting sieve
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- Prime counts and logarithm checkpoints from `721925470` through `722340718`. -/
def gs2138 : List (ℕ × ℕ × ℕ) := [(26372, 20397468991, 20397468996), (26416, 0, 0), (26028, 0, 0),
  (25922, 0, 0), (25890, 0, 0), (25770, 0, 0), (26170, 0, 0), (26084, 0, 0), (25488, 0, 0), (25576,
  0, 0), (25902, 0, 0), (25710, 0, 0), (26322, 0, 0), (26310, 0, 0), (26132, 0, 0), (25156, 0, 0)]

theorem chunk2138 : resEqT (outerT3 2 1 1 10 721925470 721899254932770417 721901571749062047
  20397432445 20397432483 gs2138)
    722340718 722315918795725194 722318236346647275 20398007473 20398007514 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
