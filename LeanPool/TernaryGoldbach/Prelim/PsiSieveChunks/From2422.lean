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

/-- Prime counts and logarithm checkpoints from `838693810` through `839110948`. -/
def gs2422 : List (ℕ × ℕ × ℕ) := [(24312, 20547385236, 20547385241), (24588, 0, 0), (25412, 0, 0),
  (25116, 0, 0), (25080, 0, 0), (24762, 0, 0), (25582, 0, 0), (26190, 0, 0), (26288, 0, 0), (26226,
  0, 0), (26502, 0, 0), (27004, 0, 0), (27168, 0, 0), (27080, 0, 0), (27688, 0, 0), (28140, 0, 0)]

theorem chunk2422 : resEqT (outerT3 2 1 1 10 838693810 838670429630496593 838672909086174476
  20547356236 20547356268 gs2422)
    839110948 839083210152636749 839085690234105118 20547853476 20547853511 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
