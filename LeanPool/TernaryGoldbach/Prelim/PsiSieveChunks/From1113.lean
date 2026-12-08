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

/-- Prime counts and logarithm checkpoints from `303716822` through `304128566`. -/
def gs1113 : List (ℕ × ℕ × ℕ) := [(14572, 19531654294, 19531654299), (13946, 0, 0), (13634, 0, 0),
  (13712, 0, 0), (13243, 0, 0), (13185, 0, 0), (13283, 0, 0), (12716, 0, 0), (12813, 0, 0), (12951,
  0, 0), (12501, 0, 0), (12775, 0, 0), (13263, 0, 0), (13751, 0, 0), (13439, 0, 0), (13439, 0, 0),
  (13243, 0, 0), (13068, 0, 0), (13010, 0, 0), (12775, 0, 0), (12208, 0, 0), (12677, 0, 0), (13107,
  0, 0), (12522, 0, 0), (12071, 0, 0), (12229, 0, 0), (11915, 0, 0), (11506, 0, 0), (11720, 0, 0),
  (11974, 0, 0), (12072, 0, 0), (12424, 0, 0)]

theorem chunk1113 : resEqT (outerT3 2 1 1 10 303716822 303696539350348432 303698075246891501
  19531606269 19531606365 gs1113)
    304128566 304106658330539680 304108195118991728 19532961042 19532961132 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
