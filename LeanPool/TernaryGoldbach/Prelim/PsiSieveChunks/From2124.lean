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

/-- Prime counts and logarithm checkpoints from `716143007` through `716543943`. -/
def gs2124 : List (ℕ × ℕ × ℕ) := [(24876, 20389425168, 20389425173), (24672, 0, 0), (24611, 0, 0),
  (24590, 0, 0), (25182, 0, 0), (24836, 0, 0), (24978, 0, 0), (24917, 0, 0), (25284, 0, 0), (25060,
  0, 0), (24876, 0, 0), (25346, 0, 0), (25732, 0, 0), (25509, 0, 0), (24938, 0, 0), (25529, 0, 0)]

theorem chunk2124 : resEqT (outerT3 2 1 1 10 716143007 716114361550493685 716116668167694279
  20389390415 20389390456 gs2124)
    716543943 716515894985965968 716518202292567583 20389950113 20389950154 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
