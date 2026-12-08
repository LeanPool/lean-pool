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

/-- Prime counts and logarithm checkpoints from `995772556` through `996183762`. -/
def gs2803 : List (ℕ × ℕ × ℕ) := [(28821, 20719058372, 20719058377), (29111, 0, 0), (29256, 0, 0),
  (29174, 0, 0), (29401, 0, 0), (29526, 0, 0), (28241, 0, 0), (28821, 0, 0), (28614, 0, 0), (29858,
  0, 0), (30002, 0, 0), (29796, 0, 0), (30147, 0, 0), (30438, 0, 0)]

theorem chunk2803 : resEqT (outerT3 2 1 1 10 995772556 995738265702855549 995740947473675800
  20719029418 20719029446 gs2803)
    996183762 996150930432338054 996153612791023394 20719442283 20719442312 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
