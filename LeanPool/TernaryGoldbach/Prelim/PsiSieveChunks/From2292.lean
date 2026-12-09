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

/-- Prime counts and logarithm checkpoints from `784904471` through `785317819`. -/
def gs2292 : List (ℕ × ℕ × ℕ) := [(19130, 20481096945, 20481096950), (18905, 0, 0), (18187, 0, 0),
  (18844, 0, 0), (19621, 0, 0), (19171, 0, 0), (19643, 0, 0), (19601, 0, 0), (19888, 0, 0), (19683,
  0, 0), (20052, 0, 0), (19970, 0, 0), (20031, 0, 0), (20196, 0, 0), (19703, 0, 0), (19499, 0, 0),
  (19438, 0, 0), (19847, 0, 0), (20093, 0, 0), (21015, 0, 0), (20831, 0, 0)]

theorem chunk2292 : resEqT (outerT3 2 1 1 10 784904471 784867569010258593 784869964973438229
  20481072557 20481072595 gs2292)
    785317819 785282131475216541 785284527946671530 20481599041 20481599078 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
