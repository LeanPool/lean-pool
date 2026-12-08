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

/-- Prime counts and logarithm checkpoints from `886968688` through `887372366`. -/
def gs2539 : List (ℕ × ℕ × ℕ) := [(19780, 20603342537, 20603342542), (18977, 0, 0), (19202, 0, 0),
  (18915, 0, 0), (19018, 0, 0), (19697, 0, 0), (20316, 0, 0), (19326, 0, 0), (19842, 0, 0), (19203,
  0, 0), (19389, 0, 0), (19492, 0, 0), (19635, 0, 0), (19719, 0, 0), (19450, 0, 0), (18956, 0, 0),
  (18565, 0, 0), (19141, 0, 0), (18544, 0, 0), (18482, 0, 0), (18029, 0, 0)]

theorem chunk2539 : resEqT (outerT3 2 1 1 10 886968688 886928904669556150 886931454653502810
  20603320219 20603320260 gs2539)
    887372366 887331518385466879 887334068793346493 20603775242 20603775272 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
