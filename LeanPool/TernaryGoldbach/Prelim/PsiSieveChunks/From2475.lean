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

/-- Prime counts and logarithm checkpoints from `860606504` through `861021318`. -/
def gs2475 : List (ℕ × ℕ × ℕ) := [(27384, 20573179752, 20573179757), (27157, 0, 0), (26829, 0, 0),
  (26231, 0, 0), (25924, 0, 0), (25676, 0, 0), (25635, 0, 0), (26335, 0, 0), (25964, 0, 0), (25265,
  0, 0), (25060, 0, 0), (25141, 0, 0), (25163, 0, 0), (25409, 0, 0), (26314, 0, 0), (25327, 0, 0)]

theorem chunk2475 : resEqT (outerT3 2 1 1 10 860606504 860575216172423025 860577728169888335
  20573147921 20573147952 gs2475)
    861021318 860988123798019782 860990636400629044 20573629807 20573629839 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
