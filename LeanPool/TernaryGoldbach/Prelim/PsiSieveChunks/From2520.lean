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

/-- Prime counts and logarithm checkpoints from `879158201` through `879569655`. -/
def gs2520 : List (ℕ × ℕ × ℕ) := [(25455, 20594504369, 20594504374), (25291, 0, 0), (25126, 0, 0),
  (25477, 0, 0), (25620, 0, 0), (25827, 0, 0), (26815, 0, 0), (25600, 0, 0), (26176, 0, 0), (26177,
  0, 0), (25827, 0, 0), (26094, 0, 0), (25662, 0, 0), (25456, 0, 0), (25704, 0, 0), (25147, 0, 0)]

theorem chunk2520 : resEqT (outerT3 2 1 1 10 879158201 879124355605145029 879126895849999886
  20594475400 20594475435 gs2520)
    879569655 879535302132944636 879537842961765102 20594943303 20594943334 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
