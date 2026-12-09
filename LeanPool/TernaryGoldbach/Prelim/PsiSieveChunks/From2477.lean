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

/-- Prime counts and logarithm checkpoints from `861426636` through `861841593`. -/
def gs2477 : List (ℕ × ℕ × ℕ) := [(24402, 20574128776, 20574128781), (24587, 0, 0), (24792, 0, 0),
  (25081, 0, 0), (25760, 0, 0), (25369, 0, 0), (25677, 0, 0), (25596, 0, 0), (26809, 0, 0), (27365,
  0, 0), (26295, 0, 0), (26706, 0, 0), (27365, 0, 0), (27056, 0, 0), (26213, 0, 0), (25884, 0, 0)]

theorem chunk2477 : resEqT (outerT3 2 1 1 10 861426636 861392338228605429 861394851410072864
  20574100434 20574100468 gs2477)
    861841593 861808330504867148 861810844295875232 20574582027 20574582061 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
