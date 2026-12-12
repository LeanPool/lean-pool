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

/-- Prime counts and logarithm checkpoints from `857713690` through `858134700`. -/
def gs2468 : List (ℕ × ℕ × ℕ) := [(27290, 20569812721, 20569812726), (27460, 0, 0), (27338, 0, 0),
  (26218, 0, 0), (26660, 0, 0), (25860, 0, 0), (25914, 0, 0), (25798, 0, 0), (25904, 0, 0), (26026,
  0, 0), (26424, 0, 0), (25470, 0, 0), (25806, 0, 0), (25878, 0, 0), (26424, 0, 0), (26540, 0, 0)]

theorem chunk2468 : resEqT (outerT3 2 1 1 10 857713690 857686655746784578 857689163313457089
  20569780891 20569780925 gs2468)
    858134700 858108567225829624 858111075422235356 20570271622 20570271656 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
