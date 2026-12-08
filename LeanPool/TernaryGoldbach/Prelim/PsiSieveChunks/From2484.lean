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

/-- Prime counts and logarithm checkpoints from `864292520` through `864707302`. -/
def gs2484 : List (ℕ × ℕ × ℕ) := [(26669, 20577452688, 20577452693), (26504, 0, 0), (26279, 0, 0),
  (25887, 0, 0), (26546, 0, 0), (26669, 0, 0), (27369, 0, 0), (28152, 0, 0), (28871, 0, 0), (28398,
  0, 0), (28316, 0, 0), (28337, 0, 0), (28974, 0, 0), (28897, 0, 0), (28914, 0, 0)]

theorem chunk2484 : resEqT (outerT3 2 1 1 10 864292520 864260391613355888 864262908933846084
  20577421818 20577421852 gs2484)
    864707302 864678796895865355 864681314868132045 20577901611 20577901644 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
