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

/-- Prime counts and logarithm checkpoints from `711616662` through `712021678`. -/
def gs2113 : List (ℕ × ℕ × ℕ) := [(22878, 20383082075, 20383082080), (22678, 0, 0), (22268, 0, 0),
  (23344, 0, 0), (23066, 0, 0), (23826, 0, 0), (23620, 0, 0), (24150, 0, 0), (23694, 0, 0), (24200,
  0, 0), (24886, 0, 0), (24390, 0, 0), (24710, 0, 0), (24958, 0, 0), (24546, 0, 0), (24090, 0, 0),
  (23712, 0, 0)]

theorem chunk2113 : resEqT (outerT3 2 1 1 10 711616662 711593394753818361 711595693997600639
  20383049909 20383049948 gs2113)
    712021678 711998329748004581 712000629657680956 20383618896 20383618938 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
