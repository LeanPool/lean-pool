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

/-- Prime counts and logarithm checkpoints from `840763332` through `841163488`. -/
def gs2427 : List (ℕ × ℕ × ℕ) := [(25368, 20549850935, 20549850940), (25626, 0, 0), (25534, 0, 0),
  (24960, 0, 0), (24708, 0, 0), (25100, 0, 0), (24714, 0, 0), (24618, 0, 0), (24916, 0, 0), (24614,
  0, 0), (24502, 0, 0), (24860, 0, 0), (25060, 0, 0), (24938, 0, 0), (25228, 0, 0), (25410, 0, 0)]

theorem chunk2427 : resEqT (outerT3 2 1 1 10 840763332 840737821741659619 840740304304482135
  20549820750 20549820785 gs2427)
    841163488 841138485931289876 841140969074382526 20550296580 20550296612 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
