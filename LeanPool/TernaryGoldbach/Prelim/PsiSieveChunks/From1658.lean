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

/-- Prime counts and logarithm checkpoints from `525088723` through `525492035`. -/
def gs1658 : List (ℕ × ℕ × ℕ) := [(12108, 20079100859, 20079100864), (12329, 0, 0), (12771, 0, 0),
  (12550, 0, 0), (12469, 0, 0), (12651, 0, 0), (12550, 0, 0), (12610, 0, 0), (12530, 0, 0), (12189,
  0, 0), (12711, 0, 0), (11947, 0, 0), (11828, 0, 0), (11405, 0, 0), (11727, 0, 0), (12309, 0, 0),
  (11888, 0, 0), (12028, 0, 0), (12289, 0, 0), (12410, 0, 0), (12751, 0, 0), (12711, 0, 0), (13112,
  0, 0), (13675, 0, 0), (13695, 0, 0), (13574, 0, 0), (13153, 0, 0), (13153, 0, 0), (13133, 0, 0),
  (12731, 0, 0), (13092, 0, 0), (13233, 0, 0)]

theorem chunk1658 : resEqT (outerT3 2 1 1 10 525088723 525055001660577042 525056994044398768
  20079077774 20079077830 gs1658)
    525492035 525459140740736238 525461133608926876 20079845561 20079845621 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
