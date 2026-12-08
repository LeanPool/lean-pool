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

/-- Prime counts and logarithm checkpoints from `988747413` through `989162766`. -/
def gs2786 : List (ℕ × ℕ × ℕ) := [(26947, 20711976711, 20711976716), (27196, 0, 0), (27506, 0, 0),
  (27569, 0, 0), (27879, 0, 0), (28169, 0, 0), (27921, 0, 0), (28107, 0, 0), (27963, 0, 0), (27568,
  0, 0), (27176, 0, 0), (27838, 0, 0), (27714, 0, 0), (28231, 0, 0), (27569, 0, 0)]

theorem chunk2786 : resEqT (outerT3 2 1 1 10 988747413 988711471958036385 988714143910253052
  20711949446 20711949476 gs2786)
    989162766 989127578952468128 989130251467577092 20712369438 20712369466 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
