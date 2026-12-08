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

/-- Prime counts and logarithm checkpoints from `779187286` through `779588140`. -/
def gs2278 : List (ℕ × ℕ × ℕ) := [(14250, 20473780279, 20473780284), (14189, 0, 0), (14087, 0, 0),
  (13840, 0, 0), (13923, 0, 0), (13738, 0, 0), (13227, 0, 0), (12080, 0, 0), (13124, 0, 0), (12449,
  0, 0), (12019, 0, 0), (11732, 0, 0), (11302, 0, 0), (11076, 0, 0), (11773, 0, 0), (12080, 0, 0),
  (11999, 0, 0), (12080, 0, 0), (11937, 0, 0), (12059, 0, 0), (12306, 0, 0), (12878, 0, 0), (12715,
  0, 0), (12531, 0, 0), (12796, 0, 0), (12511, 0, 0), (12182, 0, 0), (12244, 0, 0), (12019, 0, 0),
  (11998, 0, 0), (12121, 0, 0), (11589, 0, 0)]

theorem chunk2278 : resEqT (outerT3 2 1 1 10 779187286 779145708901086258 779148099257798816
  20473761972 20473762015 gs2278)
    779588140 779543764632938526 779546155303758452 20474276293 20474276333 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
