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

/-- Prime counts and logarithm checkpoints from `863475959` through `863878699`. -/
def gs2482 : List (ℕ × ℕ × ℕ) := [(24754, 20576505279, 20576505284), (24981, 0, 0), (24816, 0, 0),
  (25578, 0, 0), (25186, 0, 0), (25722, 0, 0), (25989, 0, 0), (25434, 0, 0), (25680, 0, 0), (25166,
  0, 0), (24673, 0, 0), (24487, 0, 0), (24837, 0, 0), (24899, 0, 0), (25290, 0, 0), (25248, 0, 0)]

theorem chunk2482 : resEqT (outerT3 2 1 1 10 863475959 863441944036215800 863444460180602265
  20576476596 20576476631 gs2482)
    863878699 863845597066261482 863848113782804883 20576942906 20576942937 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
