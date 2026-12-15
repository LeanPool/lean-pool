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

/-- Prime counts and logarithm checkpoints from `854410158` through `854814826`. -/
def gs2460 : List (ℕ × ℕ × ℕ) := [(26530, 20565952963, 20565952968), (26744, 0, 0), (26220, 0, 0),
  (26368, 0, 0), (26222, 0, 0), (27618, 0, 0), (27312, 0, 0), (27258, 0, 0), (27742, 0, 0), (27998,
  0, 0), (27510, 0, 0), (27000, 0, 0), (26340, 0, 0), (26452, 0, 0), (27354, 0, 0)]

theorem chunk2460 : resEqT (outerT3 2 1 1 10 854410158 854383666971837940 854386169682975294
  20565921897 20565921931 gs2460)
    854814826 854787873940631612 854790377272734553 20566395408 20566395442 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
