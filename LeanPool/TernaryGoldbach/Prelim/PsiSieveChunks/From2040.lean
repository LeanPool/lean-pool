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

/-- Prime counts and logarithm checkpoints from `681573670` through `681989480`. -/
def gs2040 : List (ℕ × ℕ × ℕ) := [(22904, 20339948505, 20339948510), (23046, 0, 0), (23148, 0, 0),
  (21947, 0, 0), (22335, 0, 0), (22151, 0, 0), (21561, 0, 0), (21033, 0, 0), (21581, 0, 0), (20789,
  0, 0), (20931, 0, 0), (21398, 0, 0), (22131, 0, 0), (21887, 0, 0), (21379, 0, 0), (22314, 0, 0),
  (21887, 0, 0), (21521, 0, 0), (21867, 0, 0)]

theorem chunk2040 : resEqT (outerT3 2 1 1 10 681573670 681544360439547618 681546611029970639
  20339914882 20339914923 gs2040)
    681989480 681958405633489281 681960656878151359 20340524770 20340524812 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
