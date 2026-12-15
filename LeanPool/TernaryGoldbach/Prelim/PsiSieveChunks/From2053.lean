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

/-- Prime counts and logarithm checkpoints from `686910575` through `687323730`. -/
def gs2053 : List (ℕ × ℕ × ℕ) := [(25232, 20347751404, 20347751409), (25375, 0, 0), (25856, 0, 0),
  (26264, 0, 0), (26507, 0, 0), (25842, 0, 0), (25799, 0, 0), (25856, 0, 0), (26772, 0, 0), (26003,
  0, 0), (25538, 0, 0), (25049, 0, 0), (25274, 0, 0), (25863, 0, 0), (25925, 0, 0), (26000, 0, 0)]

theorem chunk2053 : resEqT (outerT3 2 1 1 10 686910575 686883389687235711 686885648280649682
  20347714655 20347714693 gs2053)
    687323730 687298081852878004 687300341212710236 20348315942 20348315984 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
