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

/-- Prime counts and logarithm checkpoints from `940789686` through `941206584`. -/
def gs2670 : List (ℕ × ℕ × ℕ) := [(20807, 20662252286, 20662252291), (20705, 0, 0), (21117, 0, 0),
  (21593, 0, 0), (22150, 0, 0), (22110, 0, 0), (21634, 0, 0), (21676, 0, 0), (21365, 0, 0), (20829,
  0, 0), (20456, 0, 0), (20415, 0, 0), (20560, 0, 0), (20787, 0, 0), (20870, 0, 0), (19796, 0, 0),
  (19774, 0, 0), (20230, 0, 0), (20312, 0, 0), (19712, 0, 0)]

theorem chunk2670 : resEqT (outerT3 2 1 1 10 940789686 940749149220039025 940751761383560762
  20662230156 20662230188 gs2670)
    941206584 941164691548150294 941167304158034972 20662673194 20662673226 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
