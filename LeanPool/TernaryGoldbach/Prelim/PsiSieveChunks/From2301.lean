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

/-- Prime counts and logarithm checkpoints from `788587431` through `788992802`. -/
def gs2301 : List (ℕ × ℕ × ℕ) := [(17414, 20485775921, 20485775926), (17045, 0, 0), (17331, 0, 0),
  (17373, 0, 0), (17065, 0, 0), (17905, 0, 0), (18479, 0, 0), (19135, 0, 0), (19544, 0, 0), (20220,
  0, 0), (20589, 0, 0), (20241, 0, 0), (19893, 0, 0), (19769, 0, 0), (19893, 0, 0), (20036, 0, 0),
  (20610, 0, 0), (20589, 0, 0), (21307, 0, 0), (20630, 0, 0), (20303, 0, 0)]

theorem chunk2301 : resEqT (outerT3 2 1 1 10 788587431 788548681640035051 788551082279987412
  20485753821 20485753861 gs2301)
    788992802 788957418273100997 788959819404002035 20486267737 20486267777 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
