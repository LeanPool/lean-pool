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

/-- Prime counts and logarithm checkpoints from `815014060` through `815429325`. -/
def gs2365 : List (ℕ × ℕ × ℕ) := [(28032, 20518750314, 20518750319), (28304, 0, 0), (28152, 0, 0),
  (28732, 0, 0), (28763, 0, 0), (27476, 0, 0), (26840, 0, 0), (27414, 0, 0), (26963, 0, 0), (27476,
  0, 0), (27414, 0, 0), (27927, 0, 0), (26984, 0, 0), (27332, 0, 0), (27456, 0, 0)]

theorem chunk2365 : resEqT (outerT3 2 1 1 10 815014060 814986705133414950 814989146937114722
  20518715904 20518715941 gs2365)
    815429325 815400346744533213 815402789233329264 20519225293 20519225329 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
