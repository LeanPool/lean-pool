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

/-- Prime counts and logarithm checkpoints from `913903977` through `914305723`. -/
def gs2605 : List (ℕ × ℕ × ℕ) := [(24327, 20633262682, 20633262687), (24390, 0, 0), (24121, 0, 0),
  (24286, 0, 0), (24327, 0, 0), (24060, 0, 0), (24657, 0, 0), (25050, 0, 0), (25380, 0, 0), (24740,
  0, 0), (25504, 0, 0), (25442, 0, 0), (25814, 0, 0), (26349, 0, 0), (26908, 0, 0), (26391, 0, 0)]

theorem chunk2605 : resEqT (outerT3 2 1 1 10 913903977 913867843178213158 913870419009528227
  20633236050 20633236082 gs2605)
    914305723 914270834930680946 914273411299340961 20633675548 20633675578 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
