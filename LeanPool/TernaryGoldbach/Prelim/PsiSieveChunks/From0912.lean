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

/-- Prime counts and logarithm checkpoints from `222679834` through `223074393`. -/
def gs912 : List (ℕ × ℕ × ℕ) := [(10726, 19221293740, 19221293745), (10841, 0, 0), (10765, 0, 0),
  (10284, 0, 0), (10515, 0, 0), (10169, 0, 0), (10245, 0, 0), (10438, 0, 0), (10265, 0, 0), (10515,
  0, 0), (10246, 0, 0), (10342, 0, 0), (9708, 0, 0), (9554, 0, 0), (9707, 0, 0), (9324, 0, 0),
  (9592, 0, 0), (9419, 0, 0), (9285, 0, 0), (9343, 0, 0), (9381, 0, 0), (8631, 0, 0), (8651, 0, 0),
  (9054, 0, 0), (9208, 0, 0), (9381, 0, 0), (9343, 0, 0), (9516, 0, 0), (9477, 0, 0), (9420, 0, 0),
  (9765, 0, 0), (10131, 0, 0), (9843, 0, 0), (10112, 0, 0), (10284, 0, 0), (10228, 0, 0), (10208, 0,
  0), (9996, 0, 0), (10247, 0, 0), (10400, 0, 0)]

theorem chunk912 : resEqT (outerT3 2 1 1 10 222679834 222660715272012422 222662028350406419
  19221245522 19221245632 gs912)
    223074393 223054941563330054 223056255553179756 19223015814 19223015933 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
