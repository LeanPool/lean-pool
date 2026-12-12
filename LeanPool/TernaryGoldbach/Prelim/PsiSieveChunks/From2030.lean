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

/-- Prime counts and logarithm checkpoints from `677453697` through `677859784`. -/
def gs2030 : List (ℕ × ℕ × ℕ) := [(22246, 20333884599, 20333884604), (21351, 0, 0), (20985, 0, 0),
  (21128, 0, 0), (21311, 0, 0), (21372, 0, 0), (21107, 0, 0), (21128, 0, 0), (21331, 0, 0), (21433,
  0, 0), (21372, 0, 0), (21067, 0, 0), (20844, 0, 0), (21026, 0, 0), (20884, 0, 0), (21311, 0, 0),
  (21535, 0, 0), (22165, 0, 0), (22491, 0, 0)]

theorem chunk2030 : resEqT (outerT3 2 1 1 10 677453697 677423887182963681 677426130881910420
  20333851746 20333851785 gs2030)
    677859784 677830142906806797 677832387236552195 20334450996 20334451037 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
