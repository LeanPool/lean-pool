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

/-- Prime counts and logarithm checkpoints from `816249658` through `816658866`. -/
def gs2368 : List (ℕ × ℕ × ℕ) := [(25530, 20520262094, 20520262099), (25532, 0, 0), (25446, 0, 0),
  (25854, 0, 0), (26092, 0, 0), (25998, 0, 0), (25782, 0, 0), (25844, 0, 0), (25336, 0, 0), (25110,
  0, 0), (25370, 0, 0), (24868, 0, 0), (25320, 0, 0), (25902, 0, 0), (25494, 0, 0), (25730, 0, 0)]

theorem chunk2368 : resEqT (outerT3 2 1 1 10 816249658 816224910814142274 816227354609256853
  20520230802 20520230836 gs2368)
    816658866 816633534851796304 816635979271134945 20520732003 20520732038 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
