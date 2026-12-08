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

/-- Prime counts and logarithm checkpoints from `728537070` through `728943906`. -/
def gs2154 : List (ℕ × ℕ × ℕ) := [(23532, 20406581365, 20406581370), (23758, 0, 0), (24228, 0, 0),
  (24032, 0, 0), (24306, 0, 0), (23512, 0, 0), (23330, 0, 0), (23134, 0, 0), (23846, 0, 0), (24052,
  0, 0), (23618, 0, 0), (23734, 0, 0), (24230, 0, 0), (24274, 0, 0), (24540, 0, 0), (24152, 0, 0),
  (24558, 0, 0)]

theorem chunk2154 : resEqT (outerT3 2 1 1 10 728537070 728515004992358177 728517332483633780
  20406549048 20406549086 gs2154)
    728943906 728919712894389727 728922041037482979 20407107320 20407107358 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
