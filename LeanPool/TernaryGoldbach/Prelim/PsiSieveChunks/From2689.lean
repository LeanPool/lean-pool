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

/-- Prime counts and logarithm checkpoints from `948580835` through `948985703`. -/
def gs2689 : List (ℕ × ℕ × ℕ) := [(23193, 20670502015, 20670502020), (23089, 0, 0), (22614, 0, 0),
  (22491, 0, 0), (23172, 0, 0), (22201, 0, 0), (22098, 0, 0), (21415, 0, 0), (22015, 0, 0), (22325,
  0, 0), (22181, 0, 0), (22159, 0, 0), (22821, 0, 0), (23090, 0, 0), (22429, 0, 0), (22883, 0, 0),
  (22222, 0, 0), (22470, 0, 0)]

theorem chunk2689 : resEqT (outerT3 2 1 1 10 948580835 948542429938045545 948545050199449653
  20670477554 20670477583 gs2689)
    948985703 948947141176657352 948949761902629319 20670904276 20670904306 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
