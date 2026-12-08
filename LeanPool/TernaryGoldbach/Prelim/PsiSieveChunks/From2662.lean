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

/-- Prime counts and logarithm checkpoints from `937502543` through `937913297`. -/
def gs2662 : List (ℕ × ℕ × ℕ) := [(24027, 20658755654, 20658755659), (24026, 0, 0), (24337, 0, 0),
  (24730, 0, 0), (25493, 0, 0), (25288, 0, 0), (24399, 0, 0), (24213, 0, 0), (23737, 0, 0), (24172,
  0, 0), (23800, 0, 0), (23697, 0, 0), (24130, 0, 0), (24090, 0, 0), (24068, 0, 0), (23511, 0, 0),
  (23036, 0, 0)]

theorem chunk2662 : resEqT (outerT3 2 1 1 10 937502543 937465332756518568 937467941241766715
  20658730010 20658730042 gs2662)
    937913297 937875020105920152 937877629102814840 20659168050 20659168086 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
