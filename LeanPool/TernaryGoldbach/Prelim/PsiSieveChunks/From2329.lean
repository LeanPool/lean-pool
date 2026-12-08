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

/-- Prime counts and logarithm checkpoints from `800157045` through `800577115`. -/
def gs2329 : List (ℕ × ℕ × ℕ) := [(26036, 20500351108, 20500351113), (25872, 0, 0), (26816, 0, 0),
  (26918, 0, 0), (26159, 0, 0), (26118, 0, 0), (25422, 0, 0), (25668, 0, 0), (26385, 0, 0), (26262,
  0, 0), (26508, 0, 0), (26898, 0, 0), (27082, 0, 0), (26591, 0, 0), (25729, 0, 0), (25606, 0, 0)]

theorem chunk2329 : resEqT (outerT3 2 1 1 10 800157045 800126507275369955 800128925585078954
  20500318555 20500318590 gs2329)
    800577115 800546358830207447 800548777812277448 20500843401 20500843438 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
