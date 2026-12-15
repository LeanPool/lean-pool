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

/-- Prime counts and logarithm checkpoints from `992038137` through `992461989`. -/
def gs2794 : List (ℕ × ℕ × ℕ) := [(27677, 20715300005, 20715300010), (27407, 0, 0), (27366, 0, 0),
  (27365, 0, 0), (28278, 0, 0), (28857, 0, 0), (28733, 0, 0), (28444, 0, 0), (28443, 0, 0), (28816,
  0, 0), (28878, 0, 0), (28568, 0, 0), (28671, 0, 0), (28340, 0, 0), (28009, 0, 0)]

theorem chunk2794 : resEqT (outerT3 2 1 1 10 992038137 992002820897200735 992005497450137084
  20715272094 20715272122 gs2794)
    992461989 992427881655553470 992430558793346590 20715699255 20715699286 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
