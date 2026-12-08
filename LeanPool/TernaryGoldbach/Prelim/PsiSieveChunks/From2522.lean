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

/-- Prime counts and logarithm checkpoints from `879987441` through `880399800`. -/
def gs2522 : List (ℕ × ℕ × ℕ) := [(26240, 20595448009, 20595448014), (26672, 0, 0), (25951, 0, 0),
  (25663, 0, 0), (25765, 0, 0), (26199, 0, 0), (26033, 0, 0), (26652, 0, 0), (26281, 0, 0), (26178,
  0, 0), (25725, 0, 0), (25313, 0, 0), (25457, 0, 0), (25313, 0, 0), (24345, 0, 0), (24572, 0, 0)]

theorem chunk2522 : resEqT (outerT3 2 1 1 10 879987441 879954351960996900 879956893394267899
  20595418176 20595418210 gs2522)
    880399800 880364493478830379 880367035495935005 20595886663 20595886697 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
