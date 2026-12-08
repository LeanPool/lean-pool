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

/-- Prime counts and logarithm checkpoints from `707517750` through `707933422`. -/
def gs2103 : List (ℕ × ℕ × ℕ) := [(23700, 20377306770, 20377306775), (23208, 0, 0), (23644, 0, 0),
  (23484, 0, 0), (22626, 0, 0), (22590, 0, 0), (22230, 0, 0), (22208, 0, 0), (23020, 0, 0), (23142,
  0, 0), (22716, 0, 0), (23540, 0, 0), (23488, 0, 0), (23144, 0, 0), (22950, 0, 0), (23182, 0, 0),
  (23306, 0, 0), (23494, 0, 0)]

theorem chunk2103 : resEqT (outerT3 2 1 1 10 707517750 707494865629395308 707497158434537740
  20377273255 20377273294 gs2103)
    707933422 707910282368743943 707912575839672515 20377860591 20377860631 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
