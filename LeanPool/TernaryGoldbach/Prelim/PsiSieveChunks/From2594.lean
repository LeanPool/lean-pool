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

/-- Prime counts and logarithm checkpoints from `909344504` through `909752981`. -/
def gs2594 : List (ℕ × ℕ × ℕ) := [(19535, 20628256052, 20628256057), (19639, 0, 0), (19742, 0, 0),
  (20216, 0, 0), (20279, 0, 0), (20546, 0, 0), (20485, 0, 0), (20443, 0, 0), (20897, 0, 0), (20114,
  0, 0), (19907, 0, 0), (20010, 0, 0), (19887, 0, 0), (20175, 0, 0), (21124, 0, 0), (20506, 0, 0),
  (21165, 0, 0), (21702, 0, 0), (21063, 0, 0), (21042, 0, 0)]

theorem chunk2594 : resEqT (outerT3 2 1 1 10 909344504 909303729264178117 909306299234632819
  20628234554 20628234588 gs2594)
    909752981 909713637147594637 909716207564846357 20628683655 20628683685 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
