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

/-- Prime counts and logarithm checkpoints from `748812035` through `749218058`. -/
def gs2203 : List (ℕ × ℕ × ℕ) := [(19004, 20434023931, 20434023936), (18473, 0, 0), (18064, 0, 0),
  (18167, 0, 0), (18167, 0, 0), (17696, 0, 0), (17002, 0, 0), (17124, 0, 0), (16982, 0, 0), (16920,
  0, 0), (16798, 0, 0), (16981, 0, 0), (17165, 0, 0), (17023, 0, 0), (17451, 0, 0), (18044, 0, 0),
  (18167, 0, 0), (18392, 0, 0), (18044, 0, 0), (17799, 0, 0), (17942, 0, 0), (17166, 0, 0), (17452,
  0, 0)]

theorem chunk2203 : resEqT (outerT3 2 1 1 10 748812035 748776310739068367 748778670236909817
  20433998539 20433998572 gs2203)
    749218058 749180827323132848 749183187288380985 20434540610 20434540650 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
