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

/-- Prime counts and logarithm checkpoints from `873352608` through `873777352`. -/
def gs2506 : List (ℕ × ℕ × ℕ) := [(28104, 20587882112, 20587882117), (27850, 0, 0), (28146, 0, 0),
  (28388, 0, 0), (28704, 0, 0), (28270, 0, 0), (27752, 0, 0), (27676, 0, 0), (27602, 0, 0), (28138,
  0, 0), (28190, 0, 0), (27892, 0, 0), (29862, 0, 0), (28674, 0, 0), (29496, 0, 0)]

theorem chunk2506 : resEqT (outerT3 2 1 1 10 873352608 873324857624047152 873327389277750864
  20587849919 20587849952 gs2506)
    873777352 873748271999494940 873750804320321149 20588336140 20588336174 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
