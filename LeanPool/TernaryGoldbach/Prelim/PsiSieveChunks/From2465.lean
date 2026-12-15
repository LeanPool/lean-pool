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

/-- Prime counts and logarithm checkpoints from `856460112` through `856870740`. -/
def gs2465 : List (ℕ × ℕ × ℕ) := [(26290, 20568348997, 20568349002), (26594, 0, 0), (26196, 0, 0),
  (25788, 0, 0), (26530, 0, 0), (25248, 0, 0), (25428, 0, 0), (25410, 0, 0), (25544, 0, 0), (25660,
  0, 0), (25788, 0, 0), (25530, 0, 0), (25034, 0, 0), (25260, 0, 0), (25188, 0, 0), (25140, 0, 0)]

theorem chunk2465 : resEqT (outerT3 2 1 1 10 856460112 856435688187116796 856438193857148743
  20568318286 20568318321 gs2465)
    856870740 856846010067089944 856848516335218537 20568797621 20568797654 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
