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

/-- Prime counts and logarithm checkpoints from `763918049` through `764322198`. -/
def gs2240 : List (ℕ × ℕ × ℕ) := [(16589, 20453992789, 20453992794), (16793, 0, 0), (16446, 0, 0),
  (16057, 0, 0), (16793, 0, 0), (16344, 0, 0), (16159, 0, 0), (15484, 0, 0), (15423, 0, 0), (15975,
  0, 0), (15117, 0, 0), (15586, 0, 0), (15935, 0, 0), (15689, 0, 0), (15873, 0, 0), (16057, 0, 0),
  (15750, 0, 0), (14830, 0, 0), (14441, 0, 0), (14483, 0, 0), (14646, 0, 0), (14073, 0, 0), (14052,
  0, 0), (14380, 0, 0), (15526, 0, 0), (15648, 0, 0)]

theorem chunk2240 : resEqT (outerT3 2 1 1 10 763918049 763879360260435495 763881737030493411
  20453971054 20453971095 gs2240)
    764322198 764282226693190831 764284603865187882 20454499964 20454500004 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
