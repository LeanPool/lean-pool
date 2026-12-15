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

/-- Prime counts and logarithm checkpoints from `734774423` through `735179029`. -/
def gs2169 : List (ℕ × ℕ × ℕ) := [(21845, 20415103830, 20415103835), (22356, 0, 0), (21885, 0, 0),
  (21948, 0, 0), (22273, 0, 0), (22825, 0, 0), (22111, 0, 0), (22621, 0, 0), (22498, 0, 0), (22213,
  0, 0), (22008, 0, 0), (22662, 0, 0), (23254, 0, 0), (22989, 0, 0), (22927, 0, 0), (23193, 0, 0),
  (22744, 0, 0), (22254, 0, 0)]

theorem chunk2169 : resEqT (outerT3 2 1 1 10 734774423 734742055390603394 734744393041397669
  20415074084 20415074123 gs2169)
    735179029 735147830568459096 735150168827653967 20415624584 20415624622 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
