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

/-- Prime counts and logarithm checkpoints from `520248407` through `520659402`. -/
def gs1646 : List (ℕ × ℕ × ℕ) := [(12685, 20069841341, 20069841346), (12765, 0, 0), (13106, 0, 0),
  (12303, 0, 0), (12304, 0, 0), (12765, 0, 0), (12303, 0, 0), (12163, 0, 0), (11842, 0, 0), (11601,
  0, 0), (11581, 0, 0), (12283, 0, 0), (11902, 0, 0), (11923, 0, 0), (11862, 0, 0), (11801, 0, 0),
  (11842, 0, 0), (12043, 0, 0), (11721, 0, 0), (11903, 0, 0), (11882, 0, 0), (12243, 0, 0), (11882,
  0, 0), (11782, 0, 0), (11601, 0, 0), (11561, 0, 0), (11120, 0, 0), (11942, 0, 0), (11742, 0, 0),
  (12143, 0, 0), (12826, 0, 0), (12745, 0, 0), (12484, 0, 0), (12344, 0, 0)]

theorem chunk1646 : resEqT (outerT3 2 1 1 10 520248407 520215474548839903 520217461632392170
  20069816935 20069816988 gs1646)
    520659402 520625930226454224 520627917786035928 20070606617 20070606676 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
