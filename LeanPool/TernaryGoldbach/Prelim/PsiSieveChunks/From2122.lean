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

/-- Prime counts and logarithm checkpoints from `715304549` through `715728421`. -/
def gs2122 : List (ℕ × ℕ × ℕ) := [(26914, 20388256575, 20388256580), (26668, 0, 0), (25670, 0, 0),
  (26159, 0, 0), (26669, 0, 0), (26262, 0, 0), (26405, 0, 0), (26092, 0, 0), (26442, 0, 0), (26430,
  0, 0), (26936, 0, 0), (26914, 0, 0), (26873, 0, 0), (26670, 0, 0), (26363, 0, 0), (26405, 0, 0)]

theorem chunk2122 : resEqT (outerT3 2 1 1 10 715304549 715277972777011736 715280277891018392
  20388218934 20388218972 gs2122)
    715728421 715701339906434134 715703645789740376 20388811333 20388811372 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
