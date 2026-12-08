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

/-- Prime counts and logarithm checkpoints from `750848448` through `751256691`. -/
def gs2208 : List (ℕ × ℕ × ℕ) := [(18292, 20436738748, 20436738753), (18373, 0, 0), (18128, 0, 0),
  (17883, 0, 0), (17923, 0, 0), (17066, 0, 0), (16432, 0, 0), (16493, 0, 0), (15941, 0, 0), (16412,
  0, 0), (16329, 0, 0), (16943, 0, 0), (17147, 0, 0), (16902, 0, 0), (16596, 0, 0), (17433, 0, 0),
  (17618, 0, 0), (17024, 0, 0), (16882, 0, 0), (16555, 0, 0), (16718, 0, 0), (16432, 0, 0), (16350,
  0, 0), (16371, 0, 0)]

theorem chunk2208 : resEqT (outerT3 2 1 1 10 750848448 750811936874022145 750814298750045539
  20436714369 20436714409 gs2208)
    751256691 751217876509575971 751220238836533398 20437257930 20437257971 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
