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

/-- Prime counts and logarithm checkpoints from `798480316` through `798903850`. -/
def gs2325 : List (ℕ × ℕ × ℕ) := [(24452, 20498251494, 20498251499), (23622, 0, 0), (24010, 0, 0),
  (23382, 0, 0), (23790, 0, 0), (23768, 0, 0), (23602, 0, 0), (23334, 0, 0), (23912, 0, 0), (23772,
  0, 0), (22686, 0, 0), (22704, 0, 0), (22458, 0, 0), (23044, 0, 0), (23336, 0, 0), (23808, 0, 0),
  (23790, 0, 0), (24064, 0, 0)]

theorem chunk2325 : resEqT (outerT3 2 1 1 10 798480316 798455613085773629 798458028795927268
  20498220855 20498220892 gs2325)
    798903850 798880177396798530 798882593717794468 20498751139 20498751176 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
