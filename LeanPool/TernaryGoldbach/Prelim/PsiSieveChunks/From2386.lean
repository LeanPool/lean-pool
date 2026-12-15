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

/-- Prime counts and logarithm checkpoints from `823721782` through `824127726`. -/
def gs2386 : List (ℕ × ℕ × ℕ) := [(25874, 20529374796, 20529374801), (25864, 0, 0), (25326, 0, 0),
  (24962, 0, 0), (25842, 0, 0), (25266, 0, 0), (25504, 0, 0), (25730, 0, 0), (25738, 0, 0), (25800,
  0, 0), (24884, 0, 0), (24754, 0, 0), (24530, 0, 0), (24666, 0, 0), (25540, 0, 0), (25664, 0, 0)]

theorem chunk2386 : resEqT (outerT3 2 1 1 10 823721782 823696299491121595 823698754611689411
  20529343371 20529343405 gs2386)
    824127726 824102456580472738 824104912310754389 20529836066 20529836101 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
