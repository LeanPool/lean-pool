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

/-- Prime counts and logarithm checkpoints from `950602532` through `951015629`. -/
def gs2694 : List (ℕ × ℕ × ℕ) := [(19371, 20672626961, 20672626966), (19433, 0, 0), (19805, 0, 0),
  (20591, 0, 0), (19950, 0, 0), (20073, 0, 0), (19330, 0, 0), (18875, 0, 0), (18895, 0, 0), (18979,
  0, 0), (19247, 0, 0), (19660, 0, 0), (19371, 0, 0), (19433, 0, 0), (19516, 0, 0), (20053, 0, 0),
  (20074, 0, 0), (19806, 0, 0), (19950, 0, 0), (20157, 0, 0), (20528, 0, 0)]

theorem chunk2694 : resEqT (outerT3 2 1 1 10 950602532 950560240039541380 950562862542056263
  20672606568 20672606600 gs2694)
    951015629 950975060725593970 950977683643829323 20673041038 20673041069 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
