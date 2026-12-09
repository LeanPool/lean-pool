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

/-- Prime counts and logarithm checkpoints from `863878699` through `864292520`. -/
def gs2483 : List (ℕ × ℕ × ℕ) := [(25681, 20576972647, 20576972652), (25537, 0, 0), (25619, 0, 0),
  (26031, 0, 0), (26072, 0, 0), (26340, 0, 0), (25722, 0, 0), (25311, 0, 0), (24816, 0, 0), (25394,
  0, 0), (25475, 0, 0), (25846, 0, 0), (26175, 0, 0), (26504, 0, 0), (26382, 0, 0), (26916, 0, 0)]

theorem chunk2483 : resEqT (outerT3 2 1 1 10 863878699 863845597066261482 863848113782804883
  20576942906 20576942937 gs2483)
    864292520 864260391613355888 864262908933846084 20577421818 20577421852 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
