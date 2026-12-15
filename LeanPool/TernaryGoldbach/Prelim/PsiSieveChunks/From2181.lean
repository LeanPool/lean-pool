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

/-- Prime counts and logarithm checkpoints from `739712117` through `740128047`. -/
def gs2181 : List (ℕ × ℕ × ℕ) := [(23547, 20421803467, 20421803472), (23608, 0, 0), (23752, 0, 0),
  (23710, 0, 0), (23670, 0, 0), (24385, 0, 0), (24466, 0, 0), (24528, 0, 0), (24814, 0, 0), (24732,
  0, 0), (25201, 0, 0), (24875, 0, 0), (24855, 0, 0), (25120, 0, 0), (25059, 0, 0), (25202, 0, 0),
  (24406, 0, 0)]

theorem chunk2181 : resEqT (outerT3 2 1 1 10 739712117 739681269179614801 739683614172544118
  20421771621 20421771657 gs2181)
    740128047 740097837856341671 740100183524481530 20422333745 20422333784 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
