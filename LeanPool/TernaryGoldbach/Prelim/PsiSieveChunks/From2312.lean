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

/-- Prime counts and logarithm checkpoints from `793124276` through `793541625`. -/
def gs2312 : List (ℕ × ℕ × ℕ) := [(26701, 20491524146, 20491524151), (26804, 0, 0), (26373, 0, 0),
  (26292, 0, 0), (25533, 0, 0), (25042, 0, 0), (25185, 0, 0), (24632, 0, 0), (24489, 0, 0), (24406,
  0, 0), (23608, 0, 0), (23627, 0, 0), (23546, 0, 0), (22870, 0, 0), (22809, 0, 0), (22664, 0, 0),
  (22768, 0, 0)]

theorem chunk2312 : resEqT (outerT3 2 1 1 10 793124276 793094652598992601 793097060114047047
  20491490467 20491490502 gs2312)
    793541625 793507417675704042 793509825816486760 20492016535 20492016572 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
