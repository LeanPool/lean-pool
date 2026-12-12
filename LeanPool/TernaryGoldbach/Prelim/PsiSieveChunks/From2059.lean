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

/-- Prime counts and logarithm checkpoints from `689387626` through `689792946`. -/
def gs2059 : List (ℕ × ℕ × ℕ) := [(24986, 20351350504, 20351350509), (24930, 0, 0), (25260, 0, 0),
  (25428, 0, 0), (25558, 0, 0), (25328, 0, 0), (25030, 0, 0), (25356, 0, 0), (25530, 0, 0), (25904,
  0, 0), (26442, 0, 0), (25848, 0, 0), (25366, 0, 0), (25344, 0, 0), (24816, 0, 0), (24194, 0, 0)]

theorem chunk2059 : resEqT (outerT3 2 1 1 10 689387626 689362690975435092 689364954141289685
  20351314244 20351314283 gs2059)
    689792946 689769112242003001 689771376142086187 20351902013 20351902053 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
