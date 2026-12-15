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

/-- Prime counts and logarithm checkpoints from `783672417` through `784089501`. -/
def gs2289 : List (ℕ × ℕ × ℕ) := [(18637, 20479525434, 20479525439), (18842, 0, 0), (18637, 0, 0),
  (18493, 0, 0), (18760, 0, 0), (19047, 0, 0), (18637, 0, 0), (18371, 0, 0), (18187, 0, 0), (18493,
  0, 0), (19191, 0, 0), (19558, 0, 0), (19088, 0, 0), (19047, 0, 0), (18965, 0, 0), (19539, 0, 0),
  (19313, 0, 0), (19436, 0, 0), (19600, 0, 0), (19354, 0, 0), (19006, 0, 0), (18883, 0, 0)]

theorem chunk2289 : resEqT (outerT3 2 1 1 10 783672417 783635065992702499 783637460540832777
  20479501637 20479501674 gs2289)
    784089501 784052177167165686 784054572208469560 20480033712 20480033751 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
