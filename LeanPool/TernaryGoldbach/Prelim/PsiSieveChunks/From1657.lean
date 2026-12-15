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

/-- Prime counts and logarithm checkpoints from `524685144` through `525088723`. -/
def gs1657 : List (ℕ × ℕ × ℕ) := [(11726, 20078331261, 20078331266), (11807, 0, 0), (11746, 0, 0),
  (12509, 0, 0), (12911, 0, 0), (12791, 0, 0), (12851, 0, 0), (12449, 0, 0), (12088, 0, 0), (12188,
  0, 0), (11847, 0, 0), (11987, 0, 0), (11506, 0, 0), (11405, 0, 0), (11887, 0, 0), (11786, 0, 0),
  (11727, 0, 0), (11807, 0, 0), (11646, 0, 0), (11847, 0, 0), (11746, 0, 0), (11426, 0, 0), (11184,
  0, 0), (11807, 0, 0), (11486, 0, 0), (11264, 0, 0), (11305, 0, 0), (11566, 0, 0), (11747, 0, 0),
  (11987, 0, 0), (11767, 0, 0), (11747, 0, 0), (12088, 0, 0), (11948, 0, 0)]

theorem chunk1657 : resEqT (outerT3 2 1 1 10 524685144 524651058733563589 524653050661379048
  20078308887 20078308943 gs1657)
    525088723 525055001660577042 525056994044398768 20079077774 20079077830 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
