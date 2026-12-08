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

/-- Prime counts and logarithm checkpoints from `792714212` through `793124276`. -/
def gs2311 : List (ℕ × ℕ × ℕ) := [(25369, 20491005326, 20491005331), (25020, 0, 0), (25185, 0, 0),
  (25614, 0, 0), (25492, 0, 0), (25594, 0, 0), (24529, 0, 0), (24611, 0, 0), (25471, 0, 0), (25759,
  0, 0), (26434, 0, 0), (26005, 0, 0), (26455, 0, 0), (26476, 0, 0), (26086, 0, 0), (25964, 0, 0)]

theorem chunk2311 : resEqT (outerT3 2 1 1 10 792714212 792683270942716253 792685677808214497
  20490973309 20490973345 gs2311)
    793124276 793094652598992601 793097060114047047 20491490467 20491490502 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
