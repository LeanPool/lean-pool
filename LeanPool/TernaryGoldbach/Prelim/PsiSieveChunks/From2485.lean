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

/-- Prime counts and logarithm checkpoints from `864707302` through `865133956`. -/
def gs2485 : List (ℕ × ℕ × ℕ) := [(29450, 20577935683, 20577935688), (29769, 0, 0), (29037, 0, 0),
  (28954, 0, 0), (29078, 0, 0), (28542, 0, 0), (28687, 0, 0), (28152, 0, 0), (28193, 0, 0), (27596,
  0, 0), (27926, 0, 0), (27329, 0, 0), (27863, 0, 0), (27803, 0, 0), (28275, 0, 0)]

theorem chunk2485 : resEqT (outerT3 2 1 1 10 864707302 864678796895865355 864681314868132045
  20577901611 20577901644 gs2485)
    865133956 865103755920450161 865106274572500722 20578394898 20578394933 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
