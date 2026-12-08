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

/-- Prime counts and logarithm checkpoints from `229443675` through `229808426`. -/
def gs929 : List (ℕ × ℕ × ℕ) := [(9221, 19251208318, 19251208323), (9242, 0, 0), (8644, 0, 0),
  (9145, 0, 0), (9164, 0, 0), (9261, 0, 0), (9395, 0, 0), (9414, 0, 0), (9377, 0, 0), (8779, 0, 0),
  (8779, 0, 0), (8625, 0, 0), (8491, 0, 0), (9087, 0, 0), (9203, 0, 0), (9473, 0, 0), (9395, 0, 0),
  (9261, 0, 0), (8702, 0, 0), (8683, 0, 0), (8607, 0, 0), (8433, 0, 0), (8394, 0, 0), (8741, 0, 0),
  (8895, 0, 0), (8568, 0, 0), (9164, 0, 0), (9338, 0, 0), (9492, 0, 0), (9588, 0, 0), (9531, 0, 0),
  (8934, 0, 0), (8933, 0, 0), (9088, 0, 0), (9049, 0, 0), (9204, 0, 0), (9665, 0, 0), (9704, 0, 0),
  (10031, 0, 0), (10051, 0, 0)]

theorem chunk929 : resEqT (outerT3 2 1 1 10 229443675 229422602147430287 229423932884029458
  19251168071 19251168191 gs929)
    229808426 229788350601896729 229789682095282806 19252756535 19252756643 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
