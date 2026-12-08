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

/-- Prime counts and logarithm checkpoints from `971798394` through `972224121`. -/
def gs2745 : List (ℕ × ℕ × ℕ) := [(30091, 20694689889, 20694689894), (30567, 0, 0), (30256, 0, 0),
  (29926, 0, 0), (29925, 0, 0), (30278, 0, 0), (29615, 0, 0), (30464, 0, 0), (30526, 0, 0), (30443,
  0, 0), (31168, 0, 0), (31188, 0, 0), (30774, 0, 0), (30506, 0, 0)]

theorem chunk2745 : resEqT (outerT3 2 1 1 10 971798394 971766137888886374 971768788241823169
  20694658913 20694658944 gs2745)
    972224121 972192120929942586 972194771927279727 20695096899 20695096930 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
