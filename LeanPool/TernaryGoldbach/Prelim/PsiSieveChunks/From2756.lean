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

/-- Prime counts and logarithm checkpoints from `976329887` through `976733312`. -/
def gs2756 : List (ℕ × ℕ × ℕ) := [(23722, 20699335381, 20699335386), (24074, 0, 0), (23764, 0, 0),
  (23805, 0, 0), (23349, 0, 0), (22957, 0, 0), (23370, 0, 0), (23081, 0, 0), (23412, 0, 0), (23494,
  0, 0), (23557, 0, 0), (23909, 0, 0), (23991, 0, 0), (24013, 0, 0), (24778, 0, 0), (24095, 0, 0),
  (24054, 0, 0)]

theorem chunk2756 : resEqT (outerT3 2 1 1 10 976329887 976291116895768310 976293773413876386
  20699311070 20699311102 gs2756)
    976733312 976695109149719846 976697766142566576 20699724191 20699724223 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
