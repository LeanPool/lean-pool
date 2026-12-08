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

/-- Prime counts and logarithm checkpoints from `861021318` through `861426636`. -/
def gs2476 : List (ℕ × ℕ × ℕ) := [(25492, 20573659425, 20573659430), (25327, 0, 0), (26499, 0, 0),
  (26233, 0, 0), (26541, 0, 0), (26417, 0, 0), (25842, 0, 0), (25512, 0, 0), (25554, 0, 0), (25903,
  0, 0), (24731, 0, 0), (24093, 0, 0), (24196, 0, 0), (24545, 0, 0), (24217, 0, 0), (24216, 0, 0)]

theorem chunk2476 : resEqT (outerT3 2 1 1 10 861021318 860988123798019782 860990636400629044
  20573629807 20573629839 gs2476)
    861426636 861392338228605429 861394851410072864 20574100434 20574100468 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
