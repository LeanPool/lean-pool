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

/-- Prime counts and logarithm checkpoints from `847783162` through `848188422`. -/
def gs2444 : List (ℕ × ℕ × ℕ) := [(28878, 20558169516, 20558169521), (28916, 0, 0), (28734, 0, 0),
  (28798, 0, 0), (29810, 0, 0), (28834, 0, 0), (29390, 0, 0), (29106, 0, 0), (29424, 0, 0), (29226,
  0, 0), (28556, 0, 0), (28578, 0, 0), (28741, 0, 0), (28269, 0, 0)]

theorem chunk2444 : resEqT (outerT3 2 1 1 10 847783162 847754637388384705 847757130059070574
  20558135439 20558135474 gs2444)
    848188422 848159205306066206 848161698648909549 20558613349 20558613381 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
