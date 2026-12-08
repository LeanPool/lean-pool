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

/-- Prime counts and logarithm checkpoints from `848188422` through `848615560`. -/
def gs2445 : List (ℕ × ℕ × ℕ) := [(29030, 20558647588, 20558647593), (28907, 0, 0), (28742, 0, 0),
  (28063, 0, 0), (27632, 0, 0), (27817, 0, 0), (28105, 0, 0), (28680, 0, 0), (28208, 0, 0), (29071,
  0, 0), (28813, 0, 0), (28962, 0, 0), (29074, 0, 0), (28272, 0, 0), (27762, 0, 0)]

theorem chunk2445 : resEqT (outerT3 2 1 1 10 848188422 848159205306066206 848161698648909549
  20558613349 20558613381 gs2445)
    848615560 848588206819304589 848590700863084026 20559116809 20559116844 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
