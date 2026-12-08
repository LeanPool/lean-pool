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

/-- Prime counts and logarithm checkpoints from `782032057` through `782439884`. -/
def gs2285 : List (ℕ × ℕ × ℕ) := [(15195, 20477425719, 20477425724), (15461, 0, 0), (15870, 0, 0),
  (15789, 0, 0), (15891, 0, 0), (15666, 0, 0), (15912, 0, 0), (15461, 0, 0), (15768, 0, 0), (15830,
  0, 0), (15543, 0, 0), (15461, 0, 0), (15338, 0, 0), (14786, 0, 0), (15072, 0, 0), (15297, 0, 0),
  (15236, 0, 0), (15523, 0, 0), (15748, 0, 0), (15891, 0, 0), (15994, 0, 0), (16157, 0, 0), (16301,
  0, 0), (15973, 0, 0), (16260, 0, 0), (16404, 0, 0)]

theorem chunk2285 : resEqT (outerT3 2 1 1 10 782032057 781991322726050286 781993715567231601
  20477406271 20477406314 gs2285)
    782439884 782400097713222529 782402490955278206 20477927636 20477927672 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
