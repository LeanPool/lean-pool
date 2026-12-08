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

/-- Prime counts and logarithm checkpoints from `717781015` through `718203516`. -/
def gs2128 : List (ℕ × ℕ × ℕ) := [(25959, 20391711250, 20391711255), (25776, 0, 0), (25675, 0, 0),
  (26020, 0, 0), (26429, 0, 0), (26714, 0, 0), (26796, 0, 0), (26388, 0, 0), (26715, 0, 0), (26572,
  0, 0), (26729, 0, 0), (26522, 0, 0), (25918, 0, 0), (26558, 0, 0), (26940, 0, 0), (26790, 0, 0)]

theorem chunk2128 : resEqT (outerT3 2 1 1 10 717781015 717753391996048862 717755701441552234
  20391675067 20391675108 gs2128)
    718203516 718177075555954888 718179385766152431 20392263517 20392263555 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
