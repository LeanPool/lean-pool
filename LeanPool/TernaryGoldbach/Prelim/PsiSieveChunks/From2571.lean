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

/-- Prime counts and logarithm checkpoints from `900028774` through `900442017`. -/
def gs2571 : List (ℕ × ℕ × ℕ) := [(12536, 20617951218, 20617951223), (12557, 0, 0), (12124, 0, 0),
  (12330, 0, 0), (12185, 0, 0), (12701, 0, 0), (12701, 0, 0), (12660, 0, 0), (12702, 0, 0), (12268,
  0, 0), (12000, 0, 0), (12062, 0, 0), (11484, 0, 0), (11836, 0, 0), (12185, 0, 0), (12475, 0, 0),
  (11876, 0, 0), (12021, 0, 0), (12392, 0, 0), (12598, 0, 0), (12165, 0, 0), (12454, 0, 0), (12371,
  0, 0), (13176, 0, 0), (12990, 0, 0), (13031, 0, 0), (12701, 0, 0), (12908, 0, 0), (13031, 0, 0),
  (12763, 0, 0), (13093, 0, 0), (13402, 0, 0), (13465, 0, 0)]

theorem chunk2571 : resEqT (outerT3 2 1 1 10 900028774 899981309728377328 899983872499619949
  20617937269 20617937313 gs2571)
    900442017 900395569807237914 900398132858738776 20618396309 20618396350 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
