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

/-- Prime counts and logarithm checkpoints from `816658866` through `817078018`. -/
def gs2369 : List (ℕ × ℕ × ℕ) := [(25906, 20520763740, 20520763745), (25398, 0, 0), (26102, 0, 0),
  (26220, 0, 0), (25450, 0, 0), (24740, 0, 0), (25140, 0, 0), (25030, 0, 0), (25004, 0, 0), (24144,
  0, 0), (24390, 0, 0), (23986, 0, 0), (24384, 0, 0), (24006, 0, 0), (23264, 0, 0), (22932, 0, 0),
  (23056, 0, 0)]

theorem chunk2369 : resEqT (outerT3 2 1 1 10 816658866 816633534851796304 816635979271134945
  20520732003 20520732038 gs2369)
    817078018 817055363992045564 817057809033083305 20521245123 20521245159 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
