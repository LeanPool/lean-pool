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

/-- Prime counts and logarithm checkpoints from `782439884` through `782852370`. -/
def gs2286 : List (ℕ × ℕ × ℕ) := [(16157, 20477948299, 20477948304), (16097, 0, 0), (16587, 0, 0),
  (16015, 0, 0), (15932, 0, 0), (15953, 0, 0), (15728, 0, 0), (15318, 0, 0), (14950, 0, 0), (14847,
  0, 0), (14826, 0, 0), (14704, 0, 0), (15032, 0, 0), (15420, 0, 0), (15503, 0, 0), (15564, 0, 0),
  (15420, 0, 0), (15954, 0, 0), (16403, 0, 0), (16813, 0, 0), (16486, 0, 0), (16261, 0, 0), (16813,
  0, 0), (16547, 0, 0), (16588, 0, 0), (16568, 0, 0)]

theorem chunk2286 : resEqT (outerT3 2 1 1 10 782439884 782400097713222529 782402490955278206
  20477927636 20477927672 gs2286)
    782852370 782812323501296994 782814717152437324 20478454672 20478454714 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
