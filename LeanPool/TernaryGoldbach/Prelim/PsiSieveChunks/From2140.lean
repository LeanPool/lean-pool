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

/-- Prime counts and logarithm checkpoints from `722760120` through `723176070`. -/
def gs2140 : List (ℕ × ℕ × ℕ) := [(24258, 20398621501, 20398621506), (23638, 0, 0), (23672, 0, 0),
  (23698, 0, 0), (24074, 0, 0), (24300, 0, 0), (25338, 0, 0), (25678, 0, 0), (25526, 0, 0), (25174,
  0, 0), (24462, 0, 0), (24462, 0, 0), (24786, 0, 0), (24752, 0, 0), (24570, 0, 0), (24238, 0, 0),
  (23324, 0, 0)]

theorem chunk2140 : resEqT (outerT3 2 1 1 10 722760120 722736612942477671 722738931199451558
  20398587922 20398587961 gs2140)
    723176070 723153096465834516 723155415414607301 20399163259 20399163298 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
