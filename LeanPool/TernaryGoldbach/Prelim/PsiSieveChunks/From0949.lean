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

/-- Prime counts and logarithm checkpoints from `236923797` through `237335731`. -/
def gs949 : List (ℕ × ℕ × ℕ) := [(10876, 19283295017, 19283295022), (10915, 0, 0), (11417, 0, 0),
  (11725, 0, 0), (12110, 0, 0), (12092, 0, 0), (11744, 0, 0), (11899, 0, 0), (11725, 0, 0), (11995,
  0, 0), (11880, 0, 0), (12227, 0, 0), (12284, 0, 0), (12227, 0, 0), (11841, 0, 0), (11803, 0, 0),
  (11706, 0, 0), (11513, 0, 0), (12015, 0, 0), (12072, 0, 0), (12613, 0, 0), (12169, 0, 0), (12594,
  0, 0), (12439, 0, 0), (12150, 0, 0), (12381, 0, 0), (12922, 0, 0), (12979, 0, 0), (12690, 0, 0),
  (12613, 0, 0), (12594, 0, 0), (12497, 0, 0), (12691, 0, 0), (12536, 0, 0)]

theorem chunk949 : resEqT (outerT3 2 1 1 10 236923797 236903889050308688 236905237020731335
  19283249056 19283249176 gs949)
    237335731 237317243519375923 237318592587711436 19284986220 19284986346 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
