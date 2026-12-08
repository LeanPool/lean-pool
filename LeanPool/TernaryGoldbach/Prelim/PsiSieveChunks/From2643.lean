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

/-- Prime counts and logarithm checkpoints from `929674436` through `930092499`. -/
def gs2643 : List (ℕ × ℕ × ℕ) := [(21910, 20650368579, 20650368584), (21601, 0, 0), (21168, 0, 0),
  (20465, 0, 0), (20672, 0, 0), (20981, 0, 0), (20486, 0, 0), (20176, 0, 0), (20218, 0, 0), (19660,
  0, 0), (20031, 0, 0), (20507, 0, 0), (20899, 0, 0), (21353, 0, 0), (20817, 0, 0), (21188, 0, 0),
  (20920, 0, 0), (21292, 0, 0), (21477, 0, 0), (22242, 0, 0)]

theorem chunk2643 : resEqT (outerT3 2 1 1 10 929674436 929635365593285750 929637964599187149
  20650344995 20650345036 gs2643)
    930092499 930053869839435354 930056469301616140 20650794585 20650794616 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
