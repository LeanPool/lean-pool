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

/-- Prime counts and logarithm checkpoints from `923013567` through `923432021`. -/
def gs2627 : List (ℕ × ℕ × ℕ) := [(29934, 20643186919, 20643186924), (30399, 0, 0), (30810, 0, 0),
  (29789, 0, 0), (30140, 0, 0), (29851, 0, 0), (30120, 0, 0), (29191, 0, 0), (29789, 0, 0), (30120,
  0, 0), (29665, 0, 0), (29790, 0, 0), (29727, 0, 0), (29129, 0, 0)]

theorem chunk2627 : resEqT (outerT3 2 1 1 10 923013567 922982739057603285 922985328501749059
  20643154475 20643154507 gs2627)
    923432021 923400478184178798 923403068283879181 20643607729 20643607760 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
