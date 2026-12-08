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

/-- Prime counts and logarithm checkpoints from `368997272` through `369408006`. -/
def gs1273 : List (ℕ × ℕ × ℕ) := [(14223, 19726338351, 19726338356), (13888, 0, 0), (13829, 0, 0),
  (13632, 0, 0), (13355, 0, 0), (13474, 0, 0), (13277, 0, 0), (13395, 0, 0), (13533, 0, 0), (12882,
  0, 0), (12606, 0, 0), (12685, 0, 0), (12646, 0, 0), (12546, 0, 0), (12409, 0, 0), (12508, 0, 0),
  (12369, 0, 0), (12350, 0, 0), (13040, 0, 0), (13020, 0, 0), (12685, 0, 0), (12942, 0, 0), (12685,
  0, 0), (13139, 0, 0), (12725, 0, 0), (12172, 0, 0), (12093, 0, 0), (12350, 0, 0), (12705, 0, 0),
  (12390, 0, 0), (11876, 0, 0), (11305, 0, 0)]

theorem chunk1273 : resEqT (outerT3 2 1 1 10 368997272 368973077262896135 368974760038953773
  19726299772 19726299845 gs1273)
    369408006 369380850742330899 369382534239389955 19727412263 19727412339 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
