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

/-- Prime counts and logarithm checkpoints from `878747703` through `879158201`. -/
def gs2519 : List (ℕ × ℕ × ℕ) := [(24838, 20594036649, 20594036654), (25455, 0, 0), (24899, 0, 0),
  (25084, 0, 0), (25208, 0, 0), (25043, 0, 0), (25353, 0, 0), (25208, 0, 0), (25023, 0, 0), (26217,
  0, 0), (26114, 0, 0), (26362, 0, 0), (26485, 0, 0), (26671, 0, 0), (26176, 0, 0), (26362, 0, 0)]

theorem chunk2519 : resEqT (outerT3 2 1 1 10 878747703 878713253651893264 878715793313432046
  20594008370 20594008406 gs2519)
    879158201 879124355605145029 879126895849999886 20594475400 20594475435 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
