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

/-- Prime counts and logarithm checkpoints from `687323730` through `687743122`. -/
def gs2054 : List (ℕ × ℕ × ℕ) := [(26040, 20348353845, 20348353850), (26482, 0, 0), (26228, 0, 0),
  (26376, 0, 0), (26417, 0, 0), (26108, 0, 0), (26217, 0, 0), (26048, 0, 0), (26376, 0, 0), (25860,
  0, 0), (26550, 0, 0), (25846, 0, 0), (26084, 0, 0), (25984, 0, 0), (26120, 0, 0), (26656, 0, 0)]

theorem chunk2054 : resEqT (outerT3 2 1 1 10 687323730 687298081852878004 687300341212710236
  20348315942 20348315984 gs2054)
    687743122 687716815379525568 687719075524310912 20348925937 20348925978 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
