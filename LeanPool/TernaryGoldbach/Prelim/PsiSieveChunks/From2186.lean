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

/-- Prime counts and logarithm checkpoints from `741807610` through `742223232`. -/
def gs2186 : List (ℕ × ℕ × ℕ) := [(24300, 20424633237, 20424633242), (24720, 0, 0), (24462, 0, 0),
  (24536, 0, 0), (23862, 0, 0), (24522, 0, 0), (24894, 0, 0), (24270, 0, 0), (24166, 0, 0), (24284,
  0, 0), (24250, 0, 0), (24704, 0, 0), (25138, 0, 0), (24464, 0, 0), (24186, 0, 0), (24600, 0, 0),
  (24264, 0, 0)]

theorem chunk2186 : resEqT (outerT3 2 1 1 10 741807610 741783385255868040 741785733762770321
  20424600463 20424600501 gs2186)
    742223232 742199337613890780 742201686792242167 20425160587 20425160627 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
