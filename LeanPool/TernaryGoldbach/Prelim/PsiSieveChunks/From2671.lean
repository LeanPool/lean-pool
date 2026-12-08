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

/-- Prime counts and logarithm checkpoints from `941206584` through `941614482`. -/
def gs2671 : List (ℕ × ℕ × ℕ) := [(19465, 20662693888, 20662693893), (19816, 0, 0), (19321, 0, 0),
  (19527, 0, 0), (19857, 0, 0), (20498, 0, 0), (20912, 0, 0), (20518, 0, 0), (20912, 0, 0), (20539,
  0, 0), (20395, 0, 0), (20767, 0, 0), (19941, 0, 0), (20518, 0, 0), (20437, 0, 0), (20106, 0, 0),
  (20539, 0, 0), (20705, 0, 0), (21470, 0, 0), (21655, 0, 0)]

theorem chunk2671 : resEqT (outerT3 2 1 1 10 941206584 941164691548150294 941167304158034972
  20662673194 20662673226 gs2671)
    941614482 941575510918116510 941578123959486864 20663106476 20663106513 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
