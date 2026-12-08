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

/-- Prime counts and logarithm checkpoints from `891064929` through `891472777`. -/
def gs2549 : List (ℕ × ℕ × ℕ) := [(19475, 20607949708, 20607949713), (19578, 0, 0), (20238, 0, 0),
  (19310, 0, 0), (19022, 0, 0), (19248, 0, 0), (18548, 0, 0), (18692, 0, 0), (19208, 0, 0), (18898,
  0, 0), (18713, 0, 0), (17868, 0, 0), (18300, 0, 0), (18177, 0, 0), (17765, 0, 0), (17168, 0, 0),
  (18053, 0, 0), (18033, 0, 0), (17888, 0, 0), (18157, 0, 0), (17827, 0, 0), (17682, 0, 0)]

theorem chunk2549 : resEqT (outerT3 2 1 1 10 891064929 891024702960305158 891027257566362678
  20607927838 20607927873 gs2549)
    891472777 891430394924853679 891432949941304429 20608385441 20608385475 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
