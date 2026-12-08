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

/-- Prime counts and logarithm checkpoints from `244239649` through `244642400`. -/
def gs967 : List (ℕ × ℕ × ℕ) := [(11531, 19313707677, 19313707682), (11898, 0, 0), (12169, 0, 0),
  (11898, 0, 0), (11724, 0, 0), (11956, 0, 0), (12053, 0, 0), (11956, 0, 0), (11975, 0, 0), (12574,
  0, 0), (12381, 0, 0), (12015, 0, 0), (12400, 0, 0), (11918, 0, 0), (12420, 0, 0), (11879, 0, 0),
  (11898, 0, 0), (11879, 0, 0), (11725, 0, 0), (11725, 0, 0), (12285, 0, 0), (12072, 0, 0), (12594,
  0, 0), (12304, 0, 0), (12401, 0, 0), (12208, 0, 0), (12188, 0, 0), (12788, 0, 0), (12806, 0, 0),
  (12749, 0, 0), (12923, 0, 0), (12652, 0, 0), (12807, 0, 0)]

theorem chunk967 : resEqT (outerT3 2 1 1 10 244239649 244219924380208613 244221294120880864
  19313660410 19313660529 gs967)
    244642400 244623770401920935 244625141188424909 19315308051 19315308168 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
