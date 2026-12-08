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

/-- Prime counts and logarithm checkpoints from `710376112` through `710781286`. -/
def gs2110 : List (ℕ × ℕ × ℕ) := [(23826, 20381338660, 20381338665), (23540, 0, 0), (22548, 0, 0),
  (22870, 0, 0), (22880, 0, 0), (22942, 0, 0), (24164, 0, 0), (24660, 0, 0), (24220, 0, 0), (24000,
  0, 0), (23508, 0, 0), (23768, 0, 0), (23958, 0, 0), (24306, 0, 0), (24606, 0, 0), (24744, 0, 0),
  (24634, 0, 0)]

theorem chunk2110 : resEqT (outerT3 2 1 1 10 710376112 710352916030895354 710355213230073787
  20381305104 20381305144 gs2110)
    710781286 710757001098433627 710759298963428949 20381875307 20381875346 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
