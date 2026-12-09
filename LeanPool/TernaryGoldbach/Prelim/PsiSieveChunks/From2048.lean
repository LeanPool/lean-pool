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

/-- Prime counts and logarithm checkpoints from `684839136` through `685250587`. -/
def gs2048 : List (ℕ × ℕ × ℕ) := [(19938, 20344723641, 20344723646), (20712, 0, 0), (20772, 0, 0),
  (20000, 0, 0), (20427, 0, 0), (20061, 0, 0), (21058, 0, 0), (21668, 0, 0), (21871, 0, 0), (22258,
  0, 0), (22096, 0, 0), (21973, 0, 0), (22198, 0, 0), (22746, 0, 0), (22910, 0, 0), (23275, 0, 0),
  (23235, 0, 0), (22239, 0, 0), (22014, 0, 0)]

theorem chunk2048 : resEqT (outerT3 2 1 1 10 684839136 684806735693714210 684808990848710186
  20344694512 20344694553 gs2048)
    685250587 685220145642962915 685222401442001975 20345295130 20345295170 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
