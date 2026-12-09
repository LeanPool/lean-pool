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

/-- Prime counts and logarithm checkpoints from `705881772` through `706296532`. -/
def gs2099 : List (ℕ × ℕ × ℕ) := [(24118, 20374992484, 20374992489), (24410, 0, 0), (24336, 0, 0),
  (23914, 0, 0), (23588, 0, 0), (24510, 0, 0), (24058, 0, 0), (23724, 0, 0), (24990, 0, 0), (24702,
  0, 0), (24438, 0, 0), (24308, 0, 0), (24834, 0, 0), (25014, 0, 0), (25090, 0, 0), (24590, 0, 0),
  (24136, 0, 0)]

theorem chunk2099 : resEqT (outerT3 2 1 1 10 705881772 705858318428295053 705860608535330049
  20374958299 20374958339 gs2099)
    706296532 706272750715436291 706275041525805762 20375545704 20375545743 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
