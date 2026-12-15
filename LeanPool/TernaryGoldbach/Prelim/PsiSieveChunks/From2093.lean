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

/-- Prime counts and logarithm checkpoints from `703428652` through `703829592`. -/
def gs2093 : List (ℕ × ℕ × ℕ) := [(23708, 20371510711, 20371510716), (23212, 0, 0), (23198, 0, 0),
  (22842, 0, 0), (22464, 0, 0), (21970, 0, 0), (22962, 0, 0), (23174, 0, 0), (23248, 0, 0), (23972,
  0, 0), (23536, 0, 0), (23084, 0, 0), (23814, 0, 0), (24274, 0, 0), (24728, 0, 0), (25384, 0, 0),
  (25370, 0, 0)]

theorem chunk2093 : resEqT (outerT3 2 1 1 10 703428652 703405384994988100 703407671171072341
  20371476991 20371477032 gs2093)
    703829592 703804569315065356 703806856149095941 20372046808 20372046847 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
