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

/-- Prime counts and logarithm checkpoints from `205678356` through `206079175`. -/
def gs868 : List (ℕ × ℕ × ℕ) := [(10931, 19141877270, 19141877275), (11198, 0, 0), (11142, 0, 0),
  (11352, 0, 0), (11141, 0, 0), (11524, 0, 0), (11391, 0, 0), (11046, 0, 0), (11677, 0, 0), (11659,
  0, 0), (11983, 0, 0), (11506, 0, 0), (10950, 0, 0), (11161, 0, 0), (10778, 0, 0), (10874, 0, 0),
  (10835, 0, 0), (11257, 0, 0), (10874, 0, 0), (11142, 0, 0), (11333, 0, 0), (10836, 0, 0), (10663,
  0, 0), (10989, 0, 0), (11104, 0, 0), (10950, 0, 0), (11028, 0, 0), (10989, 0, 0), (11812, 0, 0),
  (11065, 0, 0), (11162, 0, 0), (11219, 0, 0), (10874, 0, 0), (10817, 0, 0), (10855, 0, 0), (10702,
  0, 0)]

theorem chunk868 : resEqT (outerT3 2 1 1 10 205678356 205660604220234790 205661871844639116
  19141824055 19141824202 gs868)
    206079175 206060994372655191 206062263130158054 19143770929 19143771069 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
