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

/-- Prime counts and logarithm checkpoints from `872129403` through `872533450`. -/
def gs2503 : List (ℕ × ℕ × ℕ) := [(28657, 20586481224, 20586481229), (29172, 0, 0), (29151, 0, 0),
  (29217, 0, 0), (28976, 0, 0), (29890, 0, 0), (29594, 0, 0), (29378, 0, 0), (29296, 0, 0), (28925,
  0, 0), (28946, 0, 0), (27526, 0, 0), (27875, 0, 0), (27444, 0, 0)]

theorem chunk2503 : resEqT (outerT3 2 1 1 10 872129403 872098996718732476 872101526428789087
  20586448352 20586448385 gs2503)
    872533450 872501507137294622 872504037494958657 20586911533 20586911566 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
