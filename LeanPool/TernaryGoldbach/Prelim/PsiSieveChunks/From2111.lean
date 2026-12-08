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

/-- Prime counts and logarithm checkpoints from `710781286` through `711193558`. -/
def gs2111 : List (ℕ × ℕ × ℕ) := [(24476, 20381909758, 20381909763), (24310, 0, 0), (24854, 0, 0),
  (24832, 0, 0), (24464, 0, 0), (24790, 0, 0), (24788, 0, 0), (24972, 0, 0), (24496, 0, 0), (24338,
  0, 0), (23686, 0, 0), (23220, 0, 0), (23618, 0, 0), (23886, 0, 0), (23820, 0, 0), (24226, 0, 0),
  (23496, 0, 0)]

theorem chunk2111 : resEqT (outerT3 2 1 1 10 710781286 710757001098433627 710759298963428949
  20381875307 20381875346 gs2111)
    711193558 711170412216887797 711172710774397017 20382455164 20382455204 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
