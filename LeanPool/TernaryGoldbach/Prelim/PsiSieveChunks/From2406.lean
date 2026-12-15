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

/-- Prime counts and logarithm checkpoints from `832067324` through `832492160`. -/
def gs2406 : List (ℕ × ℕ × ℕ) := [(28530, 20539458199, 20539458204), (28592, 0, 0), (28490, 0, 0),
  (29310, 0, 0), (28346, 0, 0), (28489, 0, 0), (28572, 0, 0), (29003, 0, 0), (28592, 0, 0), (28716,
  0, 0), (27750, 0, 0), (27544, 0, 0), (28100, 0, 0), (27155, 0, 0), (27647, 0, 0)]

theorem chunk2406 : resEqT (outerT3 2 1 1 10 832067324 832038163778927847 832040632661654271
  20539423896 20539423932 gs2406)
    832492160 832462739136943571 832465208723648797 20539934345 20539934381 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
