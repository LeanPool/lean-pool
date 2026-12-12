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

/-- Prime counts and logarithm checkpoints from `908115557` through `908519923`. -/
def gs2591 : List (ℕ × ℕ × ℕ) := [(17946, 20626901953, 20626901958), (17534, 0, 0), (17368, 0, 0),
  (17431, 0, 0), (16646, 0, 0), (17286, 0, 0), (16420, 0, 0), (15244, 0, 0), (15140, 0, 0), (15677,
  0, 0), (15492, 0, 0), (16027, 0, 0), (16255, 0, 0), (15554, 0, 0), (15078, 0, 0), (15657, 0, 0),
  (15739, 0, 0), (15533, 0, 0), (16213, 0, 0), (16131, 0, 0), (15739, 0, 0), (16379, 0, 0), (15925,
  0, 0), (15904, 0, 0), (16048, 0, 0)]

theorem chunk2591 : resEqT (outerT3 2 1 1 10 908115557 908073233908960398 908075802796640401
  20626882174 20626882213 gs2591)
    908519923 908476287386424960 908478856622999052 20627327359 20627327395 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
