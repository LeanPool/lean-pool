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

/-- Prime counts and logarithm checkpoints from `286205419` through `286608726`. -/
def gs1070 : List (ℕ × ℕ × ℕ) := [(13437, 19472267304, 19472267309), (13397, 0, 0), (13378, 0, 0),
  (12619, 0, 0), (12931, 0, 0), (13203, 0, 0), (12989, 0, 0), (13144, 0, 0), (12697, 0, 0), (12775,
  0, 0), (12716, 0, 0), (12386, 0, 0), (12327, 0, 0), (12541, 0, 0), (12113, 0, 0), (12677, 0, 0),
  (12542, 0, 0), (12210, 0, 0), (12210, 0, 0), (11918, 0, 0), (12074, 0, 0), (11743, 0, 0), (12600,
  0, 0), (12444, 0, 0), (12503, 0, 0), (12483, 0, 0), (12464, 0, 0), (12405, 0, 0), (12736, 0, 0),
  (12873, 0, 0), (12639, 0, 0), (12133, 0, 0)]

theorem chunk1070 : resEqT (outerT3 2 1 1 10 286205419 286185020851338686 286186510858374415
  19472220309 19472220409 gs1070)
    286608726 286587428411385183 286588919329443125 19473628472 19473628568 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
