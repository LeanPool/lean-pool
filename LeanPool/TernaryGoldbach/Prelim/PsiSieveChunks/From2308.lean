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

/-- Prime counts and logarithm checkpoints from `791493796` through `791903460`. -/
def gs2308 : List (ℕ × ℕ × ℕ) := [(26760, 20489466405, 20489466410), (26207, 0, 0), (25735, 0, 0),
  (25244, 0, 0), (25920, 0, 0), (26392, 0, 0), (25306, 0, 0), (25551, 0, 0), (25920, 0, 0), (25429,
  0, 0), (25449, 0, 0), (24671, 0, 0), (25019, 0, 0), (25408, 0, 0), (24732, 0, 0), (25921, 0, 0)]

theorem chunk2308 : resEqT (outerT3 2 1 1 10 791493796 791464289174819952 791466694128668912
  20489432580 20489432615 gs2308)
    791903460 791872832823768904 791875238422944818 20489950030 20489950065 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
