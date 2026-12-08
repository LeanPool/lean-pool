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

/-- Prime counts and logarithm checkpoints from `961315253` through `961743818`. -/
def gs2720 : List (ℕ × ℕ × ℕ) := [(30758, 20683844953, 20683844958), (30840, 0, 0), (31193, 0, 0),
  (30534, 0, 0), (31108, 0, 0), (31332, 0, 0), (30642, 0, 0), (31218, 0, 0), (31265, 0, 0), (30531,
  0, 0), (30303, 0, 0), (30117, 0, 0), (29559, 0, 0), (29165, 0, 0)]

theorem chunk2720 : resEqT (outerT3 2 1 1 10 961315253 961284001174344974 961286636055184026
  20683812944 20683812975 gs2720)
    961743818 961711270959687965 961713906498789843 20684258655 20684258687 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
