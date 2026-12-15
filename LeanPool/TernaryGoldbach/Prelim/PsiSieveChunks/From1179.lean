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

/-- Prime counts and logarithm checkpoints from `330708776` through `331109442`. -/
def gs1179 : List (ℕ × ℕ × ℕ) := [(12693, 19616787093, 19616787098), (12575, 0, 0), (12653, 0, 0),
  (12693, 0, 0), (13105, 0, 0), (13203, 0, 0), (12614, 0, 0), (12458, 0, 0), (12045, 0, 0), (12870,
  0, 0), (12477, 0, 0), (12202, 0, 0), (12007, 0, 0), (11790, 0, 0), (11752, 0, 0), (12222, 0, 0),
  (12281, 0, 0), (12065, 0, 0), (11732, 0, 0), (11732, 0, 0), (11771, 0, 0), (11869, 0, 0), (12223,
  0, 0), (12046, 0, 0), (11947, 0, 0), (11870, 0, 0), (11438, 0, 0), (11555, 0, 0), (11556, 0, 0),
  (11751, 0, 0), (11301, 0, 0), (11928, 0, 0), (12242, 0, 0)]

theorem chunk1179 : resEqT (outerT3 2 1 1 10 330708776 330685098477961926 330686701523648901
  19616748675 19616748755 gs1179)
    331109442 331085900304371142 331087504101424971 19617959478 19617959560 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
