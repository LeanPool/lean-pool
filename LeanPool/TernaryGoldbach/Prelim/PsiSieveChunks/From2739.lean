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

/-- Prime counts and logarithm checkpoints from `969246021` through `969668632`. -/
def gs2739 : List (ℕ × ℕ × ℕ) := [(29756, 20692059726, 20692059731), (30481, 0, 0), (30935, 0, 0),
  (29984, 0, 0), (30667, 0, 0), (30294, 0, 0), (30439, 0, 0), (29757, 0, 0), (29735, 0, 0), (29177,
  0, 0), (30709, 0, 0), (30522, 0, 0), (30191, 0, 0), (29964, 0, 0)]

theorem chunk2739 : resEqT (outerT3 2 1 1 10 969246021 969213512419925660 969216158908029579
  20692029015 20692029045 gs2739)
    969668632 969636999627916403 969639646753647865 20692464939 20692464970 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
