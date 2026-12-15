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

/-- Prime counts and logarithm checkpoints from `876673590` through `877089703`. -/
def gs2514 : List (ℕ × ℕ × ℕ) := [(26811, 20591675871, 20591675876), (26585, 0, 0), (26564, 0, 0),
  (25575, 0, 0), (26009, 0, 0), (26440, 0, 0), (25741, 0, 0), (26729, 0, 0), (25638, 0, 0), (25576,
  0, 0), (26503, 0, 0), (25987, 0, 0), (25515, 0, 0), (25679, 0, 0), (25411, 0, 0), (25350, 0, 0)]

theorem chunk2514 : resEqT (outerT3 2 1 1 10 876673590 876641183971946325 876643720861775243
  20591645275 20591645309 gs2514)
    877089703 877055307021055391 877057844507787442 20592119814 20592119845 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
