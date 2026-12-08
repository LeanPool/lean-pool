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

/-- Prime counts and logarithm checkpoints from `954278269` through `954690347`. -/
def gs2703 : List (ℕ × ℕ × ℕ) := [(22124, 20676489055, 20676489060), (22621, 0, 0), (22745, 0, 0),
  (22476, 0, 0), (22517, 0, 0), (21732, 0, 0), (21939, 0, 0), (21959, 0, 0), (21938, 0, 0), (21464,
  0, 0), (20987, 0, 0), (21070, 0, 0), (21112, 0, 0), (21091, 0, 0), (21153, 0, 0), (21566, 0, 0),
  (21236, 0, 0), (20802, 0, 0), (21546, 0, 0)]

theorem chunk2703 : resEqT (outerT3 2 1 1 10 954278269 954238610736215478 954241236923678507
  20676465856 20676465889 gs2703)
    954690347 954650634755190848 954653261396066202 20676897586 20676897618 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
