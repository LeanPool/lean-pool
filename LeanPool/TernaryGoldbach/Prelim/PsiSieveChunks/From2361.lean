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

/-- Prime counts and logarithm checkpoints from `813344602` through `813761308`. -/
def gs2361 : List (ℕ × ℕ × ℕ) := [(28194, 20516700104, 20516700109), (28070, 0, 0), (28524, 0, 0),
  (28278, 0, 0), (28980, 0, 0), (28465, 0, 0), (27412, 0, 0), (27227, 0, 0), (26734, 0, 0), (26550,
  0, 0), (27411, 0, 0), (27474, 0, 0), (27917, 0, 0), (27630, 0, 0), (27840, 0, 0)]

theorem chunk2361 : resEqT (outerT3 2 1 1 10 813344602 813317592214086218 813320031235306167
  20516665426 20516665460 gs2361)
    813761308 813733880241205168 813736319955858041 20517177631 20517177665 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
