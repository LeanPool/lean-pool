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

/-- Prime counts and logarithm checkpoints from `740128047` through `740550523`. -/
def gs2182 : List (ℕ × ℕ × ℕ) := [(24201, 20422366461, 20422366466), (24058, 0, 0), (25080, 0, 0),
  (24651, 0, 0), (25038, 0, 0), (24794, 0, 0), (24978, 0, 0), (25161, 0, 0), (24182, 0, 0), (24508,
  0, 0), (24691, 0, 0), (24611, 0, 0), (25325, 0, 0), (25590, 0, 0), (25183, 0, 0), (25161, 0, 0),
  (25264, 0, 0)]

theorem chunk2182 : resEqT (outerT3 2 1 1 10 740128047 740097837856341671 740100183524481530
  20422333745 20422333784 gs2182)
    740550523 740521075858734142 740523422223082746 20422904399 20422904439 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
