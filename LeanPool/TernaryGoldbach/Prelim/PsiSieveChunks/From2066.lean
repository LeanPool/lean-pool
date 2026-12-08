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

/-- Prime counts and logarithm checkpoints from `692254236` through `692674902`. -/
def gs2066 : List (ℕ × ℕ × ℕ) := [(21822, 20355495359, 20355495364), (21682, 0, 0), (20726, 0, 0),
  (21606, 0, 0), (21900, 0, 0), (21874, 0, 0), (21942, 0, 0), (21770, 0, 0), (21690, 0, 0), (22000,
  0, 0), (22472, 0, 0), (22590, 0, 0), (22092, 0, 0), (22714, 0, 0), (22344, 0, 0), (23340, 0, 0),
  (22478, 0, 0), (22654, 0, 0), (22970, 0, 0)]

theorem chunk2066 : resEqT (outerT3 2 1 1 10 692254236 692232943956287977 692235211724865281
  20355463819 20355463858 gs2066)
    692674902 692652292789658439 692654561217633940 20356071311 20356071351 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
