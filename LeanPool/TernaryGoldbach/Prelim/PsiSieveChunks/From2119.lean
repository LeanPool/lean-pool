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

/-- Prime counts and logarithm checkpoints from `714075622` through `714486676`. -/
def gs2119 : List (ℕ × ℕ × ℕ) := [(22946, 20386531559, 20386531564), (22978, 0, 0), (22782, 0, 0),
  (22928, 0, 0), (22840, 0, 0), (22604, 0, 0), (22342, 0, 0), (22044, 0, 0), (22916, 0, 0), (22380,
  0, 0), (23140, 0, 0), (23808, 0, 0), (23348, 0, 0), (22608, 0, 0), (22740, 0, 0), (22996, 0, 0),
  (22638, 0, 0), (23016, 0, 0)]

theorem chunk2119 : resEqT (outerT3 2 1 1 10 714075622 714053386690078760 714055689729022026
  20386499407 20386499446 gs2119)
    714486676 714464017036260962 714466320719658553 20387074890 20387074928 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
