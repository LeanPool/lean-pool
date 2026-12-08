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

/-- Prime counts and logarithm checkpoints from `918042657` through `918443562`. -/
def gs2615 : List (ℕ × ℕ × ℕ) := [(25075, 20637781725, 20637781730), (25262, 0, 0), (25096, 0, 0),
  (25509, 0, 0), (25406, 0, 0), (24560, 0, 0), (24457, 0, 0), (25261, 0, 0), (24767, 0, 0), (25262,
  0, 0), (24910, 0, 0), (24953, 0, 0), (25179, 0, 0), (24746, 0, 0), (25055, 0, 0), (25407, 0, 0)]

theorem chunk2615 : resEqT (outerT3 2 1 1 10 918042657 918007134297530065 918009716277551040
  20637754397 20637754430 gs2615)
    918443562 918409058561136027 918411641072934651 20638191000 20638191029 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
