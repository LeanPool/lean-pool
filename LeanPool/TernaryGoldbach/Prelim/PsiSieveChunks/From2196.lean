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

/-- Prime counts and logarithm checkpoints from `745939615` through `746349177`. -/
def gs2196 : List (ℕ × ℕ × ℕ) := [(24108, 20430187526, 20430187531), (24149, 0, 0), (24538, 0, 0),
  (24211, 0, 0), (23087, 0, 0), (23761, 0, 0), (24149, 0, 0), (23660, 0, 0), (23945, 0, 0), (23863,
  0, 0), (23803, 0, 0), (24088, 0, 0), (24191, 0, 0), (24456, 0, 0), (24804, 0, 0), (24579, 0, 0),
  (24170, 0, 0)]

theorem chunk2196 : resEqT (outerT3 2 1 1 10 745939615 745909099675104101 745911455125540316
  20430155191 20430155228 gs2196)
    746349177 746318709037052432 746321065135337391 20430704095 20430704133 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
