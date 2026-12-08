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

/-- Prime counts and logarithm checkpoints from `991623202` through `992038137`. -/
def gs2793 : List (ℕ × ℕ × ℕ) := [(31488, 20714885507, 20714885512), (29996, 0, 0), (30721, 0, 0),
  (30307, 0, 0), (30203, 0, 0), (30100, 0, 0), (29706, 0, 0), (29872, 0, 0), (29334, 0, 0), (28878,
  0, 0), (28981, 0, 0), (28629, 0, 0), (28547, 0, 0), (28173, 0, 0)]

theorem chunk2793 : resEqT (outerT3 2 1 1 10 991623202 991591710053775164 991594386012872246
  20714853743 20714853772 gs2793)
    992038137 992002820897200735 992005497450137084 20715272094 20715272122 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
