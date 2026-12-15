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

/-- Prime counts and logarithm checkpoints from `543382611` through `543788200`. -/
def gs1703 : List (ℕ × ℕ × ℕ) := [(12128, 20113346571, 20113346576), (11928, 0, 0), (12169, 0, 0),
  (12069, 0, 0), (11586, 0, 0), (11425, 0, 0), (11545, 0, 0), (11888, 0, 0), (11646, 0, 0), (11586,
  0, 0), (11505, 0, 0), (11123, 0, 0), (11526, 0, 0), (12330, 0, 0), (12471, 0, 0), (12310, 0, 0),
  (13034, 0, 0), (12632, 0, 0), (12652, 0, 0), (12089, 0, 0), (12009, 0, 0), (12169, 0, 0), (11988,
  0, 0), (12069, 0, 0), (12330, 0, 0), (12230, 0, 0), (12612, 0, 0), (12411, 0, 0), (11807, 0, 0),
  (11526, 0, 0), (10802, 0, 0), (10721, 0, 0), (11405, 0, 0), (11868, 0, 0)]

theorem chunk1703 : resEqT (outerT3 2 1 1 10 543382611 543348118774875533 543350136087566780
  20113324228 20113324280 gs1703)
    543788200 543753067617908535 543755085373630657 20114070364 20114070418 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
