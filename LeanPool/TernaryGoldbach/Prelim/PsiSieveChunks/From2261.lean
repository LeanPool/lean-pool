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

/-- Prime counts and logarithm checkpoints from `772255814` through `772673972`. -/
def gs2261 : List (ℕ × ℕ × ℕ) := [(17642, 20464849260, 20464849265), (17907, 0, 0), (17416, 0, 0),
  (17519, 0, 0), (17703, 0, 0), (17191, 0, 0), (17232, 0, 0), (17887, 0, 0), (17580, 0, 0), (17948,
  0, 0), (17540, 0, 0), (17805, 0, 0), (18153, 0, 0), (18726, 0, 0), (18931, 0, 0), (18788, 0, 0),
  (18890, 0, 0), (18624, 0, 0), (18829, 0, 0), (18705, 0, 0), (18379, 0, 0), (18951, 0, 0), (19812,
  0, 0)]

theorem chunk2261 : resEqT (outerT3 2 1 1 10 772255814 772217877288471354 772220260898184404
  20464826399 20464826439 gs2261)
    772673972 772638516668592375 772640900763218997 20465367727 20465367768 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
