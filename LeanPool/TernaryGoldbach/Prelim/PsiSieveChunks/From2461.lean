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

/-- Prime counts and logarithm checkpoints from `854814826` through `855219898`. -/
def gs2461 : List (ℕ × ℕ × ℕ) := [(26054, 20566425902, 20566425907), (25570, 0, 0), (25658, 0, 0),
  (24900, 0, 0), (24580, 0, 0), (24624, 0, 0), (24470, 0, 0), (25620, 0, 0), (25264, 0, 0), (25460,
  0, 0), (25440, 0, 0), (25414, 0, 0), (25670, 0, 0), (25438, 0, 0), (25608, 0, 0), (25302, 0, 0)]

theorem chunk2461 : resEqT (outerT3 2 1 1 10 854814826 854787873940631612 854790377272734553
  20566395408 20566395442 gs2461)
    855219898 855195010679070317 855197514597854405 20566869171 20566869202 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
