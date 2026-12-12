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

/-- Prime counts and logarithm checkpoints from `740962105` through `741384696`. -/
def gs2184 : List (ℕ × ℕ × ℕ) := [(26102, 20423495266, 20423495271), (26511, 0, 0), (26082, 0, 0),
  (27042, 0, 0), (26081, 0, 0), (25449, 0, 0), (25469, 0, 0), (26246, 0, 0), (26368, 0, 0), (26817,
  0, 0), (26205, 0, 0), (27083, 0, 0), (27462, 0, 0), (26956, 0, 0), (26904, 0, 0), (25814, 0, 0)]

theorem chunk2184 : resEqT (outerT3 2 1 1 10 740962105 740933766745162571 740936113811897167
  20423460022 20423460061 gs2184)
    741384696 741359254279337884 741361602089079944 20424030187 20424030223 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
