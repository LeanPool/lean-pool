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

/-- Prime counts and logarithm checkpoints from `839110948` through `839522512`. -/
def gs2423 : List (ℕ × ℕ × ℕ) := [(27294, 20547886018, 20547886023), (27650, 0, 0), (27606, 0, 0),
  (26980, 0, 0), (27212, 0, 0), (27796, 0, 0), (27696, 0, 0), (27714, 0, 0), (28046, 0, 0), (28140,
  0, 0), (27474, 0, 0), (27292, 0, 0), (27014, 0, 0), (26914, 0, 0), (26736, 0, 0)]

theorem chunk2423 : resEqT (outerT3 2 1 1 10 839110948 839083210152636749 839085690234105118
  20547853476 20547853511 gs2423)
    839522512 839496185512602073 839498666251545150 20548343832 20548343866 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
