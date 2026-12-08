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

/-- Prime counts and logarithm checkpoints from `898002674` through `898403914`. -/
def gs2566 : List (ℕ × ℕ × ℕ) := [(15091, 20615700406, 20615700411), (14947, 0, 0), (14658, 0, 0),
  (14494, 0, 0), (14720, 0, 0), (14761, 0, 0), (14885, 0, 0), (15401, 0, 0), (14658, 0, 0), (14700,
  0, 0), (14885, 0, 0), (14844, 0, 0), (15009, 0, 0), (14864, 0, 0), (14576, 0, 0), (14844, 0, 0),
  (14597, 0, 0), (15029, 0, 0), (14391, 0, 0), (14926, 0, 0), (14349, 0, 0), (14556, 0, 0), (14658,
  0, 0), (14617, 0, 0), (15277, 0, 0), (15504, 0, 0), (15999, 0, 0)]

theorem chunk2566 : resEqT (outerT3 2 1 1 10 898002674 897957832438653193 897960393639345429
  20615683584 20615683623 gs2566)
    898403914 898360419727282722 898362981251638309 20616130299 20616130336 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
