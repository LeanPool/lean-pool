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

/-- Prime counts and logarithm checkpoints from `982939151` through `983349706`. -/
def gs2772 : List (ℕ × ℕ × ℕ) := [(23750, 20706081934, 20706081939), (24020, 0, 0), (24061, 0, 0),
  (23937, 0, 0), (24289, 0, 0), (23896, 0, 0), (24413, 0, 0), (23979, 0, 0), (24227, 0, 0), (24890,
  0, 0), (24951, 0, 0), (24352, 0, 0), (23958, 0, 0), (23523, 0, 0), (23855, 0, 0), (24310, 0, 0),
  (24144, 0, 0)]

theorem chunk2772 : resEqT (outerT3 2 1 1 10 982939151 982900197961588122 982902862078811256
  20706057761 20706057789 gs2772)
    983349706 983310989334740664 983313653939685586 20706475355 20706475383 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
