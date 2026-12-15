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

/-- Prime counts and logarithm checkpoints from `693905423` through `694317772`. -/
def gs2070 : List (ℕ × ℕ × ℕ) := [(25672, 20357883224, 20357883229), (25571, 0, 0), (26263, 0, 0),
  (26629, 0, 0), (26364, 0, 0), (25934, 0, 0), (25302, 0, 0), (25474, 0, 0), (25208, 0, 0), (25186,
  0, 0), (24690, 0, 0), (24902, 0, 0), (25708, 0, 0), (26394, 0, 0), (26666, 0, 0), (26386, 0, 0)]

theorem chunk2070 : resEqT (outerT3 2 1 1 10 693905423 693878411764718364 693880682381089503
  20357846211 20357846250 gs2070)
    694317772 694291315219210989 694293586589403582 20358440277 20358440317 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
