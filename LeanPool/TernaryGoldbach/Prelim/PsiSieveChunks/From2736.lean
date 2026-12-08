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

/-- Prime counts and logarithm checkpoints from `968011495` through `968417050`. -/
def gs2736 : List (ℕ × ℕ × ℕ) := [(28823, 20690784293, 20690784298), (29775, 0, 0), (29485, 0, 0),
  (28368, 0, 0), (28161, 0, 0), (28472, 0, 0), (28906, 0, 0), (28616, 0, 0), (28989, 0, 0), (28948,
  0, 0), (28782, 0, 0), (28741, 0, 0), (29858, 0, 0), (29631, 0, 0)]

theorem chunk2736 : resEqT (outerT3 2 1 1 10 968011495 967978092334872030 967980737051671758
  20690754506 20690754535 gs2736)
    968417050 968383821152470388 968386466456377311 20691173374 20691173405 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
