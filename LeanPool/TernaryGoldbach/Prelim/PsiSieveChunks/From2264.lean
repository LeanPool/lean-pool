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

/-- Prime counts and logarithm checkpoints from `773481235` through `773890952`. -/
def gs2264 : List (ℕ × ℕ × ℕ) := [(16067, 20466432737, 20466432742), (16087, 0, 0), (16231, 0, 0),
  (16353, 0, 0), (16333, 0, 0), (16374, 0, 0), (16373, 0, 0), (16681, 0, 0), (15965, 0, 0), (15760,
  0, 0), (15719, 0, 0), (15432, 0, 0), (15453, 0, 0), (14962, 0, 0), (15637, 0, 0), (15412, 0, 0),
  (15207, 0, 0), (15821, 0, 0), (16170, 0, 0), (15637, 0, 0), (15883, 0, 0), (15412, 0, 0), (15350,
  0, 0), (15515, 0, 0), (14982, 0, 0), (14901, 0, 0)]

theorem chunk2264 : resEqT (outerT3 2 1 1 10 773481235 773441679599295082 773444064611461378
  20466411948 20466411988 gs2264)
    773890952 773849887253089840 773852272672229638 20466941513 20466941553 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
