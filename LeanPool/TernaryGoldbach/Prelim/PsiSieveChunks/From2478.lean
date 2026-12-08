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

/-- Prime counts and logarithm checkpoints from `861841593` through `862245057`. -/
def gs2478 : List (ℕ × ℕ × ℕ) := [(25451, 20574611573, 20574611578), (25308, 0, 0), (25308, 0, 0),
  (24772, 0, 0), (24711, 0, 0), (24794, 0, 0), (24978, 0, 0), (25390, 0, 0), (25843, 0, 0), (25884,
  0, 0), (26337, 0, 0), (25472, 0, 0), (24917, 0, 0), (24979, 0, 0), (24526, 0, 0), (24794, 0, 0)]

theorem chunk2478 : resEqT (outerT3 2 1 1 10 861841593 861808330504867148 861810844295875232
  20574582027 20574582061 gs2478)
    862245057 862212049266751414 862214563632249008 20575050062 20575050094 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
