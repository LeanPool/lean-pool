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

/-- Prime counts and logarithm checkpoints from `361710041` through `362112811`. -/
def gs1255 : List (ℕ × ℕ × ℕ) := [(11292, 19706384673, 19706384678), (11312, 0, 0), (11746, 0, 0),
  (11883, 0, 0), (11864, 0, 0), (12455, 0, 0), (12219, 0, 0), (12022, 0, 0), (11982, 0, 0), (12041,
  0, 0), (12042, 0, 0), (11726, 0, 0), (11470, 0, 0), (11076, 0, 0), (10918, 0, 0), (10859, 0, 0),
  (10405, 0, 0), (10288, 0, 0), (10268, 0, 0), (9775, 0, 0), (10110, 0, 0), (10229, 0, 0), (10268,
  0, 0), (10011, 0, 0), (10111, 0, 0), (10051, 0, 0), (9873, 0, 0), (10190, 0, 0), (10346, 0, 0),
  (10406, 0, 0), (10387, 0, 0), (10445, 0, 0), (10248, 0, 0), (10170, 0, 0), (10603, 0, 0), (10840,
  0, 0), (10839, 0, 0)]

theorem chunk1255 : resEqT (outerT3 2 1 1 10 361710041 361683296252530266 361684965603422948
  19706353422 19706353492 gs1255)
    362112811 362085908130819621 362087578100047599 19707466316 19707466391 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
