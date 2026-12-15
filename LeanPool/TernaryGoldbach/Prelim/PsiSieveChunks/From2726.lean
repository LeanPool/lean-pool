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

/-- Prime counts and logarithm checkpoints from `963845886` through `964245928`. -/
def gs2726 : List (ℕ × ℕ × ℕ) := [(31210, 20686474348, 20686474353), (30942, 0, 0), (31404, 0, 0),
  (30906, 0, 0), (29880, 0, 0), (30044, 0, 0), (30168, 0, 0), (30382, 0, 0), (30810, 0, 0), (31500,
  0, 0), (31052, 0, 0), (30803, 0, 0), (30941, 0, 0)]

theorem chunk2726 : resEqT (outerT3 2 1 1 10 963845886 963815135184151260 963817773814501617
  20686441956 20686441985 gs2726)
    964245928 964215442224246058 964218081472697040 20686856917 20686856946 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
