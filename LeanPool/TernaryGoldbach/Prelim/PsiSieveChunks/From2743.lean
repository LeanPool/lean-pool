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

/-- Prime counts and logarithm checkpoints from `970946730` through `971375014`. -/
def gs2743 : List (ℕ × ℕ × ℕ) := [(30142, 20693813205, 20693813210), (29678, 0, 0), (30262, 0, 0),
  (30554, 0, 0), (31350, 0, 0), (31290, 0, 0), (30510, 0, 0), (31102, 0, 0), (31683, 0, 0), (30297,
  0, 0), (30649, 0, 0), (30256, 0, 0), (30276, 0, 0), (30235, 0, 0)]

theorem chunk2743 : resEqT (outerT3 2 1 1 10 970946730 970916392437605596 970919041503824761
  20693782147 20693782179 gs2743)
    971375014 971342647170437012 971345296885927093 20694223152 20694223183 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
