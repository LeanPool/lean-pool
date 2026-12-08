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

/-- Prime counts and logarithm checkpoints from `694317772` through `694724178`. -/
def gs2071 : List (ℕ × ℕ × ℕ) := [(26243, 20358478092, 20358478097), (26277, 0, 0), (26580, 0, 0),
  (26483, 0, 0), (25843, 0, 0), (26208, 0, 0), (25696, 0, 0), (25286, 0, 0), (25632, 0, 0), (24882,
  0, 0), (24768, 0, 0), (25068, 0, 0), (24508, 0, 0), (24452, 0, 0), (24712, 0, 0), (23768, 0, 0)]

theorem chunk2071 : resEqT (outerT3 2 1 1 10 694317772 694291315219210989 694293586589403582
  20358440277 20358440317 gs2071)
    694724178 694700769695099978 694703041801917307 20359025439 20359025480 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
