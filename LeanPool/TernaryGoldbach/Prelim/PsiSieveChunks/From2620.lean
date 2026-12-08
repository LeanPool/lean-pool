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

/-- Prime counts and logarithm checkpoints from `920128512` through `920542810`. -/
def gs2620 : List (ℕ × ℕ × ℕ) := [(29860, 20640056354, 20640056359), (30024, 0, 0), (29934, 0, 0),
  (30392, 0, 0), (30711, 0, 0), (30197, 0, 0), (30298, 0, 0), (29478, 0, 0), (28692, 0, 0), (28494,
  0, 0), (29310, 0, 0), (29340, 0, 0), (29068, 0, 0), (28500, 0, 0)]

theorem chunk2620 : resEqT (outerT3 2 1 1 10 920128512 920098946194021122 920101531213341377
  20640023888 20640023920 gs2620)
    920542810 920514743695866706 920517329363544168 20640474048 20640474079 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
