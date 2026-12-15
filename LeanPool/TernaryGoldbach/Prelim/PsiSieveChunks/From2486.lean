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

/-- Prime counts and logarithm checkpoints from `865133956` through `865536612`. -/
def gs2486 : List (ℕ × ℕ × ℕ) := [(28626, 20578428001, 20578428006), (28317, 0, 0), (28666, 0, 0),
  (28708, 0, 0), (28811, 0, 0), (28543, 0, 0), (29120, 0, 0), (29017, 0, 0), (28786, 0, 0), (28578,
  0, 0), (28748, 0, 0), (29076, 0, 0), (29044, 0, 0), (28616, 0, 0)]

theorem chunk2486 : resEqT (outerT3 2 1 1 10 865133956 865103755920450161 865106274572500722
  20578394898 20578394933 gs2486)
    865536612 865508413729809059 865510933035830127 20578860218 20578860250 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
