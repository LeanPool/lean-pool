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

/-- Prime counts and logarithm checkpoints from `719034670` through `719454774`. -/
def gs2131 : List (ℕ × ℕ × ℕ) := [(25472, 20393455556, 20393455561), (25370, 0, 0), (25432, 0, 0),
  (26084, 0, 0), (25738, 0, 0), (26105, 0, 0), (26492, 0, 0), (26920, 0, 0), (26330, 0, 0), (26145,
  0, 0), (26615, 0, 0), (26329, 0, 0), (26378, 0, 0), (26730, 0, 0), (27268, 0, 0), (26696, 0, 0)]

theorem chunk2131 : resEqT (outerT3 2 1 1 10 719034670 719006512897449385 719008824579698866
  20393420114 20393420155 gs2131)
    719454774 719427968966803226 719430281404168617 20394004203 20394004245 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
