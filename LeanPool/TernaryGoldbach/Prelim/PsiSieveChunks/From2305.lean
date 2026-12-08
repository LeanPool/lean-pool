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

/-- Prime counts and logarithm checkpoints from `790237534` through `790663148`. -/
def gs2305 : List (ℕ × ℕ × ℕ) := [(24566, 20487875218, 20487875223), (23849, 0, 0), (24033, 0, 0),
  (23787, 0, 0), (24812, 0, 0), (24709, 0, 0), (24505, 0, 0), (24443, 0, 0), (24279, 0, 0), (24648,
  0, 0), (24669, 0, 0), (25795, 0, 0), (26185, 0, 0), (26328, 0, 0), (26595, 0, 0), (26451, 0, 0),
  (25960, 0, 0)]

theorem chunk2305 : resEqT (outerT3 2 1 1 10 790237534 790205878057728019 790208280974243236
  20487844115 20487844152 gs2305)
    790663148 790632993432116316 790635397010188487 20488382561 20488382599 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
