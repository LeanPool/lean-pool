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

/-- Prime counts and logarithm checkpoints from `726481276` through `726890340`. -/
def gs2149 : List (ℕ × ℕ × ℕ) := [(24002, 20403756303, 20403756308), (24102, 0, 0), (23812, 0, 0),
  (23906, 0, 0), (23988, 0, 0), (24760, 0, 0), (25082, 0, 0), (26338, 0, 0), (26342, 0, 0), (26464,
  0, 0), (26696, 0, 0), (25942, 0, 0), (26546, 0, 0), (27240, 0, 0), (27050, 0, 0), (26794, 0, 0)]

theorem chunk2149 : resEqT (outerT3 2 1 1 10 726481276 726457536204134940 726459860366661667
  20403723248 20403723285 gs2149)
    726890340 726863902014064946 726866226879253336 20404286167 20404286204 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
