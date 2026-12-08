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

/-- Prime counts and logarithm checkpoints from `227108807` through `227520493`. -/
def gs923 : List (ℕ × ℕ × ℕ) := [(12162, 19240993334, 19240993339), (12007, 0, 0), (12392, 0, 0),
  (12565, 0, 0), (12277, 0, 0), (12122, 0, 0), (12181, 0, 0), (12238, 0, 0), (12123, 0, 0), (12334,
  0, 0), (12431, 0, 0), (12450, 0, 0), (12296, 0, 0), (11931, 0, 0), (11988, 0, 0), (12239, 0, 0),
  (12354, 0, 0), (12200, 0, 0), (12566, 0, 0), (12796, 0, 0), (12624, 0, 0), (12412, 0, 0), (12835,
  0, 0), (12893, 0, 0), (13144, 0, 0), (12835, 0, 0), (12605, 0, 0), (12643, 0, 0), (12624, 0, 0),
  (13047, 0, 0), (13220, 0, 0), (12624, 0, 0), (12528, 0, 0)]

theorem chunk923 : resEqT (outerT3 2 1 1 10 227108807 227090828751987768 227092154018469177
  19240939720 19240939851 gs923)
    227520493 227502776818693674 227504103262142824 19242750807 19242750938 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
