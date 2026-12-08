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

/-- Prime counts and logarithm checkpoints from `730188333` through `730604591`. -/
def gs2158 : List (ℕ × ℕ × ℕ) := [(25084, 20408847399, 20408847404), (25307, 0, 0), (24982, 0, 0),
  (25002, 0, 0), (24777, 0, 0), (23451, 0, 0), (23002, 0, 0), (22838, 0, 0), (23165, 0, 0), (23002,
  0, 0), (22941, 0, 0), (22838, 0, 0), (22615, 0, 0), (21920, 0, 0), (22124, 0, 0), (20962, 0, 0),
  (20940, 0, 0), (21308, 0, 0)]

theorem chunk2158 : resEqT (outerT3 2 1 1 10 730188333 730159373060314060 730161703365247525
  20408813033 20408813068 gs2158)
    730604591 730572983536748403 730575314485748266 20409382937 20409382974 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
