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

/-- Prime counts and logarithm checkpoints from `832492160` through `832911666`. -/
def gs2407 : List (ℕ × ℕ × ℕ) := [(28285, 20539968336, 20539968341), (28058, 0, 0), (27689, 0, 0),
  (27956, 0, 0), (27935, 0, 0), (27730, 0, 0), (27895, 0, 0), (27114, 0, 0), (26929, 0, 0), (27093,
  0, 0), (27669, 0, 0), (28654, 0, 0), (28873, 0, 0), (29259, 0, 0), (28367, 0, 0)]

theorem chunk2407 : resEqT (outerT3 2 1 1 10 832492160 832462739136943571 832465208723648797
  20539934345 20539934381 gs2407)
    832911666 832882087242186459 832884557515258097 20540438133 20540438170 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
