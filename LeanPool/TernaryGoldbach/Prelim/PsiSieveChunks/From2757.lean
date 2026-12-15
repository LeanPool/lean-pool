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

/-- Prime counts and logarithm checkpoints from `976733312` through `977155438`. -/
def gs2757 : List (ℕ × ℕ × ℕ) := [(24302, 20699749085, 20699749090), (24468, 0, 0), (23640, 0, 0),
  (24737, 0, 0), (25047, 0, 0), (24613, 0, 0), (24572, 0, 0), (24861, 0, 0), (24655, 0, 0), (25109,
  0, 0), (25110, 0, 0), (24965, 0, 0), (24737, 0, 0), (25069, 0, 0), (25338, 0, 0), (25627, 0, 0),
  (25276, 0, 0)]

theorem chunk2757 : resEqT (outerT3 2 1 1 10 976733312 976695109149719846 976697766142566576
  20699724191 20699724223 gs2757)
    977155438 977118691770349723 977121349283790674 20700156278 20700156311 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
