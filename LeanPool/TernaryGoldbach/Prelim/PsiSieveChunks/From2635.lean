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

/-- Prime counts and logarithm checkpoints from `926357431` through `926778726`. -/
def gs2635 : List (ℕ × ℕ × ℕ) := [(30187, 20646803296, 20646803301), (30475, 0, 0), (30538, 0, 0),
  (30177, 0, 0), (30234, 0, 0), (30660, 0, 0), (30646, 0, 0), (29712, 0, 0), (30146, 0, 0), (30435,
  0, 0), (29856, 0, 0), (30105, 0, 0), (29340, 0, 0), (28784, 0, 0)]

theorem chunk2635 : resEqT (outerT3 2 1 1 10 926357431 926326746080778938 926329340538359449
  20646770697 20646770727 gs2635)
    926778726 926747139267524310 926749734386861740 20647225379 20647225410 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
