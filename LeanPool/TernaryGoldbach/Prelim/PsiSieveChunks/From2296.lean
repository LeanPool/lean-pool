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

/-- Prime counts and logarithm checkpoints from `786544017` through `786948107`. -/
def gs2296 : List (ℕ × ℕ × ℕ) := [(22512, 20483187863, 20483187868), (22389, 0, 0), (22491, 0, 0),
  (22737, 0, 0), (22041, 0, 0), (21856, 0, 0), (22000, 0, 0), (21980, 0, 0), (22409, 0, 0), (22164,
  0, 0), (22615, 0, 0), (22471, 0, 0), (22942, 0, 0), (23229, 0, 0), (23311, 0, 0), (22717, 0, 0),
  (22267, 0, 0), (21959, 0, 0)]

theorem chunk2296 : resEqT (outerT3 2 1 1 10 786544017 786510438525961436 786512836591698566
  20483159226 20483159263 gs2296)
    786948107 786913941052544482 786916339680934461 20483672849 20483672885 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
