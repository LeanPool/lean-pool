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

/-- Prime counts and logarithm checkpoints from `887788106` through `888188217`. -/
def gs2541 : List (ℕ × ℕ × ℕ) := [(21100, 20604267417, 20604267422), (21491, 0, 0), (21738, 0, 0),
  (22542, 0, 0), (22521, 0, 0), (22604, 0, 0), (22336, 0, 0), (22521, 0, 0), (22192, 0, 0), (21594,
  0, 0), (22356, 0, 0), (21718, 0, 0), (22110, 0, 0), (22356, 0, 0), (22460, 0, 0), (22810, 0, 0),
  (22542, 0, 0), (23120, 0, 0)]

theorem chunk2541 : resEqT (outerT3 2 1 1 10 887788106 887749614719919740 887752165581169225
  20604243635 20604243668 gs2541)
    888188217 888151339798886868 888153891148693614 20604694217 20604694252 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
