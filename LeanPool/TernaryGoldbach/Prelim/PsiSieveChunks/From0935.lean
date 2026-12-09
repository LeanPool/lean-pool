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

/-- Prime counts and logarithm checkpoints from `231844131` through `232256662`. -/
def gs935 : List (ℕ × ℕ × ℕ) := [(12155, 19261628278, 19261628283), (12367, 0, 0), (12309, 0, 0),
  (12867, 0, 0), (13157, 0, 0), (13214, 0, 0), (12637, 0, 0), (12829, 0, 0), (13504, 0, 0), (13522,
  0, 0), (13523, 0, 0), (13177, 0, 0), (13137, 0, 0), (12810, 0, 0), (12348, 0, 0), (13080, 0, 0),
  (13042, 0, 0), (12367, 0, 0), (12637, 0, 0), (12869, 0, 0), (12714, 0, 0), (12829, 0, 0), (12850,
  0, 0), (12829, 0, 0), (13119, 0, 0), (13100, 0, 0), (13138, 0, 0), (12830, 0, 0), (12792, 0, 0),
  (13022, 0, 0), (13119, 0, 0), (12638, 0, 0)]

theorem chunk935 : resEqT (outerT3 2 1 1 10 231844131 231825833527588575 231827170404709808
  19261575789 19261575919 gs935)
    232256662 232238569710458796 232239907779879638 19263353551 19263353687 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
