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

/-- Prime counts and logarithm checkpoints from `929256898` through `929674436`. -/
def gs2642 : List (ℕ × ℕ × ℕ) := [(20299, 20649917632, 20649917637), (20713, 0, 0), (20299, 0, 0),
  (20217, 0, 0), (20031, 0, 0), (20197, 0, 0), (19886, 0, 0), (19970, 0, 0), (20320, 0, 0), (20733,
  0, 0), (19990, 0, 0), (20444, 0, 0), (20713, 0, 0), (21374, 0, 0), (21786, 0, 0), (22283, 0, 0),
  (21890, 0, 0), (22468, 0, 0), (21828, 0, 0), (22097, 0, 0)]

theorem chunk2642 : resEqT (outerT3 2 1 1 10 929256898 929216230324298356 929218828873159102
  20649895774 20649895805 gs2642)
    929674436 929635365593285750 929637964599187149 20650344995 20650345036 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
