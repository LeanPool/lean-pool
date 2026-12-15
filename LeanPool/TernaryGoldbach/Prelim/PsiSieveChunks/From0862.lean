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

/-- Prime counts and logarithm checkpoints from `203245891` through `203646404`. -/
def gs862 : List (ℕ × ℕ × ℕ) := [(10560, 19129979043, 19129979048), (10504, 0, 0), (10311, 0, 0),
  (10389, 0, 0), (10005, 0, 0), (10236, 0, 0), (9776, 0, 0), (10044, 0, 0), (10599, 0, 0), (10369,
  0, 0), (10561, 0, 0), (10943, 0, 0), (10772, 0, 0), (11134, 0, 0), (11346, 0, 0), (10790, 0, 0),
  (11843, 0, 0), (11613, 0, 0), (11345, 0, 0), (11269, 0, 0), (11288, 0, 0), (10848, 0, 0), (10542,
  0, 0), (10925, 0, 0), (10848, 0, 0), (10905, 0, 0), (11116, 0, 0), (11480, 0, 0), (10944, 0, 0),
  (10523, 0, 0), (10083, 0, 0), (10121, 0, 0), (9969, 0, 0), (9681, 0, 0), (9165, 0, 0), (9260, 0,
  0), (9299, 0, 0), (9107, 0, 0)]

theorem chunk862 : resEqT (outerT3 2 1 1 10 203245891 203227939071536388 203229199840070281
  19129927019 19129927159 gs862)
    203646404 203627028405506687 203628290260516842 19131895663 19131895807 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
