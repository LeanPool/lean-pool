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

/-- Prime counts and logarithm checkpoints from `971375014` through `971798394`. -/
def gs2744 : List (ℕ × ℕ × ℕ) := [(29966, 20694254012, 20694254017), (30174, 0, 0), (29800, 0, 0),
  (29801, 0, 0), (29925, 0, 0), (29904, 0, 0), (29905, 0, 0), (30173, 0, 0), (29449, 0, 0), (30174,
  0, 0), (31084, 0, 0), (30918, 0, 0), (31147, 0, 0), (30960, 0, 0)]

theorem chunk2744 : resEqT (outerT3 2 1 1 10 971375014 971342647170437012 971345296885927093
  20694223152 20694223183 gs2744)
    971798394 971766137888886374 971768788241823169 20694658913 20694658944 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
