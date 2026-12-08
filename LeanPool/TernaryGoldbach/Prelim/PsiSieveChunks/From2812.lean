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

/-- Prime counts and logarithm checkpoints from `999516586` through `999917106`. -/
def gs2812 : List (ℕ × ℕ × ℕ) := [(29432, 20722811749, 20722811754), (30582, 0, 0), (30136, 0, 0),
  (30266, 0, 0), (31300, 0, 0), (31016, 0, 0), (31222, 0, 0), (32276, 0, 0), (31419, 0, 0), (30899,
  0, 0), (30568, 0, 0), (30215, 0, 0), (31189, 0, 0)]

theorem chunk2812 : resEqT (outerT3 2 1 1 10 999516586 999488104746447205 999490791920163086
  20722782290 20722782322 gs2812)
    999917106 999884825242900282 999887513007110361 20723182924 20723182953 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
