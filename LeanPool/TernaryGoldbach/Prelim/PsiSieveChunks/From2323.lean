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

/-- Prime counts and logarithm checkpoints from `797649350` through `798064660`. -/
def gs2323 : List (ℕ × ℕ × ℕ) := [(28082, 20497214851, 20497214856), (27795, 0, 0), (27529, 0, 0),
  (27898, 0, 0), (27918, 0, 0), (28186, 0, 0), (27770, 0, 0), (27024, 0, 0), (27498, 0, 0), (27436,
  0, 0), (27482, 0, 0), (27720, 0, 0), (27574, 0, 0), (28190, 0, 0), (27208, 0, 0)]

theorem chunk2323 : resEqT (outerT3 2 1 1 10 797649350 797620947404740860 797623361742826144
  20497179630 20497179664 gs2323)
    798064660 798037844485484722 798040259529810060 20497700164 20497700198 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
