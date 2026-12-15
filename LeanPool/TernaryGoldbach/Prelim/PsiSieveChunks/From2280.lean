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

/-- Prime counts and logarithm checkpoints from `779997993` through `780401632`. -/
def gs2280 : List (ℕ × ℕ × ℕ) := [(13678, 20474819438, 20474819443), (13432, 0, 0), (13821, 0, 0),
  (13780, 0, 0), (14210, 0, 0), (13616, 0, 0), (13617, 0, 0), (13677, 0, 0), (13309, 0, 0), (12921,
  0, 0), (12756, 0, 0), (13186, 0, 0), (13125, 0, 0), (12777, 0, 0), (12920, 0, 0), (13822, 0, 0),
  (13984, 0, 0), (14661, 0, 0), (14743, 0, 0), (14968, 0, 0), (15090, 0, 0), (15869, 0, 0), (14845,
  0, 0), (14845, 0, 0), (14497, 0, 0), (14108, 0, 0), (13801, 0, 0), (13965, 0, 0), (13616, 0, 0)]

theorem chunk2280 : resEqT (outerT3 2 1 1 10 779997993 779955814557834207 779958205561428471
  20474801887 20474801928 gs2280)
    780401632 780358927361395814 780361318717560173 20475319236 20475319278 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
