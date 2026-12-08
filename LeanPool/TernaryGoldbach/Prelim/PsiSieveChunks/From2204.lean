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

/-- Prime counts and logarithm checkpoints from `749218058` through `749624540`. -/
def gs2204 : List (ℕ × ℕ × ℕ) := [(17513, 20434564004, 20434564009), (17472, 0, 0), (17860, 0, 0),
  (17963, 0, 0), (17676, 0, 0), (17922, 0, 0), (18310, 0, 0), (18760, 0, 0), (18004, 0, 0), (18065,
  0, 0), (18371, 0, 0), (17983, 0, 0), (17779, 0, 0), (17146, 0, 0), (16839, 0, 0), (17656, 0, 0),
  (17677, 0, 0), (17309, 0, 0), (16962, 0, 0), (17063, 0, 0), (17657, 0, 0), (17166, 0, 0), (17329,
  0, 0)]

theorem chunk2204 : resEqT (outerT3 2 1 1 10 749218058 749180827323132848 749183187288380985
  20434540610 20434540650 gs2204)
    749624540 749587398101599299 749589758536707880 20435083005 20435083047 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
