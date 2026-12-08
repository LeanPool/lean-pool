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

/-- Prime counts and logarithm checkpoints from `846528426` through `846944670`. -/
def gs2441 : List (ℕ × ℕ × ℕ) := [(24430, 20556683196, 20556683201), (24254, 0, 0), (24270, 0, 0),
  (24592, 0, 0), (25718, 0, 0), (25878, 0, 0), (26260, 0, 0), (26040, 0, 0), (26534, 0, 0), (26796,
  0, 0), (26634, 0, 0), (26728, 0, 0), (26832, 0, 0), (26730, 0, 0), (27540, 0, 0), (27008, 0, 0)]

theorem chunk2441 : resEqT (outerT3 2 1 1 10 846528426 846504399230909241 846506889938383862
  20556654322 20556654358 gs2441)
    846944670 846918065428862738 846920556755932079 20557145910 20557145944 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
