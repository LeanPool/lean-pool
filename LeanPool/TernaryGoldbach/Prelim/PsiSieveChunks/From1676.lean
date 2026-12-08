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

/-- Prime counts and logarithm checkpoints from `532370595` through `532782262`. -/
def gs1676 : List (ℕ × ℕ × ℕ) := [(12659, 20092874188, 20092874193), (13182, 0, 0), (12819, 0, 0),
  (12238, 0, 0), (12860, 0, 0), (12659, 0, 0), (12357, 0, 0), (12700, 0, 0), (12116, 0, 0), (11956,
  0, 0), (11996, 0, 0), (12117, 0, 0), (12900, 0, 0), (12921, 0, 0), (12840, 0, 0), (12619, 0, 0),
  (12780, 0, 0), (13081, 0, 0), (12981, 0, 0), (12739, 0, 0), (13021, 0, 0), (12981, 0, 0), (13242,
  0, 0), (13122, 0, 0), (13061, 0, 0), (13001, 0, 0), (12901, 0, 0), (12961, 0, 0), (12639, 0, 0),
  (13704, 0, 0), (14388, 0, 0), (14126, 0, 0)]

theorem chunk1676 : resEqT (outerT3 2 1 1 10 532370595 532337108278656808 532339109566830313
  20092850384 20092850439 gs1676)
    532782262 532750405842400792 532752407628704267 20093623360 20093623413 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
