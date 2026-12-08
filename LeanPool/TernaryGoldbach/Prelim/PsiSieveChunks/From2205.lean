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

/-- Prime counts and logarithm checkpoints from `749624540` through `750031831`. -/
def gs2205 : List (ℕ × ℕ × ℕ) := [(17616, 20435106523, 20435106528), (17391, 0, 0), (17922, 0, 0),
  (17575, 0, 0), (17820, 0, 0), (18066, 0, 0), (19025, 0, 0), (18761, 0, 0), (18004, 0, 0), (18474,
  0, 0), (18372, 0, 0), (18597, 0, 0), (18535, 0, 0), (18291, 0, 0), (18331, 0, 0), (19332, 0, 0),
  (18720, 0, 0), (19598, 0, 0), (19313, 0, 0), (19516, 0, 0), (19108, 0, 0), (18924, 0, 0)]

theorem chunk2205 : resEqT (outerT3 2 1 1 10 749624540 749587398101599299 749589758536707880
  20435083005 20435083047 gs2205)
    750031831 749996125376494566 749998486306259103 20435626185 20435626225 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
