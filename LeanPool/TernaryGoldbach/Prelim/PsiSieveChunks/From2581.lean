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

/-- Prime counts and logarithm checkpoints from `904083699` through `904485441`. -/
def gs2581 : List (ℕ × ℕ × ℕ) := [(12910, 20622446779, 20622446784), (12993, 0, 0), (13116, 0, 0),
  (13219, 0, 0), (12251, 0, 0), (12188, 0, 0), (12415, 0, 0), (13220, 0, 0), (13322, 0, 0), (14106,
  0, 0), (14169, 0, 0), (14085, 0, 0), (13653, 0, 0), (13611, 0, 0), (13777, 0, 0), (13549, 0, 0),
  (14086, 0, 0), (13900, 0, 0), (14540, 0, 0), (14560, 0, 0), (14292, 0, 0), (14085, 0, 0), (14602,
  0, 0), (15158, 0, 0), (15344, 0, 0), (15096, 0, 0), (14746, 0, 0), (14787, 0, 0), (13962, 0, 0)]

theorem chunk2581 : resEqT (outerT3 2 1 1 10 904083699 904036473704620927 904039039594590131
  20622432480 20622432520 gs2581)
    904485441 904439048383300273 904441614573698769 20622876745 20622876786 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
