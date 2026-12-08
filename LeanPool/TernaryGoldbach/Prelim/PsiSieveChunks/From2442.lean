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

/-- Prime counts and logarithm checkpoints from `846944670` through `847357602`. -/
def gs2442 : List (ℕ × ℕ × ℕ) := [(26950, 20557177743, 20557177748), (26736, 0, 0), (26904, 0, 0),
  (26522, 0, 0), (27354, 0, 0), (27454, 0, 0), (27728, 0, 0), (27912, 0, 0), (27802, 0, 0), (27876,
  0, 0), (27758, 0, 0), (27126, 0, 0), (27774, 0, 0), (28662, 0, 0), (28374, 0, 0)]

theorem chunk2442 : resEqT (outerT3 2 1 1 10 846944670 846918065428862738 846920556755932079
  20557145910 20557145944 gs2442)
    847357602 847329644597057316 847332136575310246 20557633344 20557633378 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
