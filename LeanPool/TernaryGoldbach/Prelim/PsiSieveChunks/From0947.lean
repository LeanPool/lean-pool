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

/-- Prime counts and logarithm checkpoints from `236105709` through `236514677`. -/
def gs947 : List (ℕ × ℕ × ℕ) := [(9602, 19279830847, 19279830852), (9255, 0, 0), (9370, 0, 0),
  (9833, 0, 0), (9699, 0, 0), (9795, 0, 0), (9891, 0, 0), (10123, 0, 0), (10662, 0, 0), (11145, 0,
  0), (11125, 0, 0), (11434, 0, 0), (10952, 0, 0), (11318, 0, 0), (11261, 0, 0), (11241, 0, 0),
  (11280, 0, 0), (11087, 0, 0), (11087, 0, 0), (11145, 0, 0), (11241, 0, 0), (10798, 0, 0), (11106,
  0, 0), (10663, 0, 0), (10875, 0, 0), (10953, 0, 0), (10759, 0, 0), (10258, 0, 0), (10548, 0, 0),
  (10277, 0, 0), (10625, 0, 0), (10219, 0, 0), (9834, 0, 0), (9565, 0, 0), (9872, 0, 0), (10259, 0,
  0), (10335, 0, 0), (10027, 0, 0), (9449, 0, 0)]

theorem chunk947 : resEqT (outerT3 2 1 1 10 236105709 236084579639216807 236085925741498501
  19279790131 19279790235 gs947)
    236514677 236493174725301858 236494521772474122 19281520765 19281520884 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
