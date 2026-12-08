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

/-- Prime counts and logarithm checkpoints from `946144523` through `946548825`. -/
def gs2683 : List (ℕ × ℕ × ℕ) := [(19780, 20667926791, 20667926796), (19325, 0, 0), (19429, 0, 0),
  (19655, 0, 0), (19842, 0, 0), (20318, 0, 0), (20131, 0, 0), (20524, 0, 0), (20586, 0, 0), (20503,
  0, 0), (20690, 0, 0), (20813, 0, 0), (20483, 0, 0), (20297, 0, 0), (20049, 0, 0), (19759, 0, 0),
  (20400, 0, 0), (20132, 0, 0), (20483, 0, 0), (21103, 0, 0)]

theorem chunk2683 : resEqT (outerT3 2 1 1 10 946144523 946102784517289567 946105402095174990
  20667905869 20667905906 gs2683)
    946548825 946508334151741925 946510952149342154 20668333095 20668333130 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
