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

/-- Prime counts and logarithm checkpoints from `909752981` through `910155154`. -/
def gs2595 : List (ℕ × ℕ × ℕ) := [(20980, 20628706730, 20628706735), (20918, 0, 0), (20568, 0, 0),
  (19866, 0, 0), (20155, 0, 0), (20196, 0, 0), (19784, 0, 0), (20155, 0, 0), (20258, 0, 0), (20444,
  0, 0), (21083, 0, 0), (21558, 0, 0), (22053, 0, 0), (22466, 0, 0), (22672, 0, 0), (22135, 0, 0),
  (22487, 0, 0), (21888, 0, 0), (22507, 0, 0)]

theorem chunk2595 : resEqT (outerT3 2 1 1 10 909752981 909713637147594637 909716207564846357
  20628683655 20628683685 gs2595)
    910155154 910117406481807636 910119977355679484 20629125625 20629125659 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
