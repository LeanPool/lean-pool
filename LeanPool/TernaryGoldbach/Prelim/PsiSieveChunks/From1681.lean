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

/-- Prime counts and logarithm checkpoints from `534406942` through `534819310`. -/
def gs1681 : List (ℕ × ℕ × ℕ) := [(13284, 20096693025, 20096693030), (13325, 0, 0), (13927, 0, 0),
  (13064, 0, 0), (12601, 0, 0), (12360, 0, 0), (12843, 0, 0), (12340, 0, 0), (12118, 0, 0), (11818,
  0, 0), (11898, 0, 0), (11677, 0, 0), (12179, 0, 0), (11637, 0, 0), (11636, 0, 0), (11958, 0, 0),
  (12220, 0, 0), (11898, 0, 0), (12441, 0, 0), (11978, 0, 0), (12139, 0, 0), (12601, 0, 0), (12903,
  0, 0), (12461, 0, 0), (12742, 0, 0), (12300, 0, 0), (12602, 0, 0), (13024, 0, 0), (13264, 0, 0),
  (12843, 0, 0), (13004, 0, 0), (12702, 0, 0), (12581, 0, 0)]

theorem chunk1681 : resEqT (outerT3 2 1 1 10 534406942 534373992188285801 534375996046728079
  20096668145 20096668196 gs1681)
    534819310 534785258068531756 534787262406558996 20097439482 20097439537 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
