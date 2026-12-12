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

/-- Prime counts and logarithm checkpoints from `988326579` through `988747413`. -/
def gs2785 : List (ℕ × ℕ × ℕ) := [(27983, 20711552057, 20711552062), (28272, 0, 0), (28044, 0, 0),
  (28914, 0, 0), (29225, 0, 0), (29143, 0, 0), (28624, 0, 0), (28438, 0, 0), (27693, 0, 0), (27299,
  0, 0), (27775, 0, 0), (27651, 0, 0), (27154, 0, 0), (27444, 0, 0), (27175, 0, 0)]

theorem chunk2785 : resEqT (outerT3 2 1 1 10 988326579 988291686779941923 988294358156281431
  20711523732 20711523761 gs2785)
    988747413 988711471958036385 988714143910253052 20711949446 20711949476 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
