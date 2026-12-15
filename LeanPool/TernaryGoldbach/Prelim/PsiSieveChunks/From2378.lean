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

/-- Prime counts and logarithm checkpoints from `820407646` through `820821642`. -/
def gs2378 : List (ℕ × ℕ × ℕ) := [(27506, 20525345428, 20525345433), (26508, 0, 0), (26646, 0, 0),
  (26046, 0, 0), (26244, 0, 0), (24996, 0, 0), (25884, 0, 0), (25792, 0, 0), (25124, 0, 0), (25150,
  0, 0), (25898, 0, 0), (25422, 0, 0), (25150, 0, 0), (25424, 0, 0), (26104, 0, 0), (26102, 0, 0)]

theorem chunk2378 : resEqT (outerT3 2 1 1 10 820407646 820380255895983923 820382705873780864
  20525311886 20525311921 gs2378)
    820821642 820795939277176916 820798389894269801 20525816380 20525816414 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
