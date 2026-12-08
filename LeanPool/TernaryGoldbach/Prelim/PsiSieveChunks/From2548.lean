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

/-- Prime counts and logarithm checkpoints from `890649382` through `891064929`. -/
def gs2548 : List (ℕ × ℕ × ℕ) := [(21123, 20607485111, 20607485116), (20835, 0, 0), (20485, 0, 0),
  (20958, 0, 0), (20402, 0, 0), (19599, 0, 0), (19598, 0, 0), (19887, 0, 0), (19846, 0, 0), (19516,
  0, 0), (19805, 0, 0), (19454, 0, 0), (18774, 0, 0), (18754, 0, 0), (19083, 0, 0), (19723, 0, 0),
  (19990, 0, 0), (19867, 0, 0), (19846, 0, 0), (18795, 0, 0), (19207, 0, 0)]

theorem chunk2548 : resEqT (outerT3 2 1 1 10 890649382 890610818232493111 890613372391683860
  20607461381 20607461413 gs2548)
    891064929 891024702960305158 891027257566362678 20607927838 20607927873 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
