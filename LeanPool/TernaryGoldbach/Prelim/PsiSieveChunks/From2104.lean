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

/-- Prime counts and logarithm checkpoints from `707933422` through `708342070`. -/
def gs2104 : List (ℕ × ℕ × ℕ) := [(23154, 20377893314, 20377893319), (22712, 0, 0), (23242, 0, 0),
  (23090, 0, 0), (23302, 0, 0), (23544, 0, 0), (23202, 0, 0), (23024, 0, 0), (22876, 0, 0), (22614,
  0, 0), (22334, 0, 0), (22156, 0, 0), (22134, 0, 0), (22296, 0, 0), (22524, 0, 0), (22286, 0, 0),
  (22368, 0, 0), (21790, 0, 0)]

theorem chunk2104 : resEqT (outerT3 2 1 1 10 707933422 707910282368743943 707912575839672515
  20377860591 20377860631 gs2104)
    708342070 708320636838883493 708322930956068598 20378437665 20378437704 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
