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

/-- Prime counts and logarithm checkpoints from `908933932` through `909344504`. -/
def gs2593 : List (ℕ × ℕ × ℕ) := [(14419, 20627798828, 20627798833), (15162, 0, 0), (15079, 0, 0),
  (14729, 0, 0), (15183, 0, 0), (16007, 0, 0), (15843, 0, 0), (15781, 0, 0), (15801, 0, 0), (15823,
  0, 0), (16317, 0, 0), (17245, 0, 0), (17555, 0, 0), (17597, 0, 0), (17761, 0, 0), (17926, 0, 0),
  (17968, 0, 0), (17844, 0, 0), (18669, 0, 0), (18958, 0, 0), (19618, 0, 0), (19865, 0, 0), (19659,
  0, 0), (19763, 0, 0)]

theorem chunk2593 : resEqT (outerT3 2 1 1 10 908933932 908888054459517014 908890624046827919
  20627782949 20627782988 gs2593)
    909344504 909303729264178117 909306299234632819 20628234554 20628234588 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
