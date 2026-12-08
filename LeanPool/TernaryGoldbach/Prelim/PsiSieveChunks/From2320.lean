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

/-- Prime counts and logarithm checkpoints from `796412351` through `796832388`. -/
def gs2320 : List (ℕ × ℕ × ℕ) := [(23448, 20495657078, 20495657083), (22772, 0, 0), (23140, 0, 0),
  (23550, 0, 0), (23305, 0, 0), (23407, 0, 0), (23407, 0, 0), (23468, 0, 0), (22834, 0, 0), (23304,
  0, 0), (23469, 0, 0), (22526, 0, 0), (22608, 0, 0), (23345, 0, 0), (23612, 0, 0), (24166, 0, 0),
  (24043, 0, 0), (23633, 0, 0)]

theorem chunk2320 : resEqT (outerT3 2 1 1 10 796412351 796379358183978743 796381770593064522
  20495627619 20495627656 gs2320)
    796832388 796799954078178932 796802367088935572 20496154893 20496154931 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
