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

/-- Prime counts and logarithm checkpoints from `901245806` through `901647652`. -/
def gs2574 : List (ℕ × ℕ × ℕ) := [(16414, 20619306803, 20619306808), (16702, 0, 0), (16826, 0, 0),
  (16887, 0, 0), (16765, 0, 0), (16619, 0, 0), (17486, 0, 0), (17465, 0, 0), (16929, 0, 0), (16806,
  0, 0), (17218, 0, 0), (17259, 0, 0), (16929, 0, 0), (16805, 0, 0), (17259, 0, 0), (16476, 0, 0),
  (15836, 0, 0), (17053, 0, 0), (16641, 0, 0), (16125, 0, 0), (15733, 0, 0), (16476, 0, 0), (16538,
  0, 0), (16599, 0, 0)]

theorem chunk2574 : resEqT (outerT3 2 1 1 10 901245806 901202178566420661 901204742291860093
  20619288575 20619288610 gs2574)
    901647652 901604217615104645 901606781703227131 20619734353 20619734391 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
