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

/-- Prime counts and logarithm checkpoints from `877089703` through `877498866`. -/
def gs2515 : List (ℕ × ℕ × ℕ) := [(24835, 20592148141, 20592148146), (24011, 0, 0), (24361, 0, 0),
  (24815, 0, 0), (24135, 0, 0), (24485, 0, 0), (24299, 0, 0), (24547, 0, 0), (24300, 0, 0), (24423,
  0, 0), (24012, 0, 0), (24279, 0, 0), (24897, 0, 0), (24074, 0, 0), (22590, 0, 0), (22241, 0, 0),
  (22859, 0, 0)]

theorem chunk2515 : resEqT (outerT3 2 1 1 10 877089703 877055307021055391 877057844507787442
  20592119814 20592119845 gs2515)
    877498866 877462396971723858 877464935001599962 20592586204 20592586238 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
