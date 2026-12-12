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

/-- Prime counts and logarithm checkpoints from `677047194` through `677453697`. -/
def gs2029 : List (ℕ × ℕ × ℕ) := [(23079, 20333285624, 20333285629), (22469, 0, 0), (22917, 0, 0),
  (22733, 0, 0), (22917, 0, 0), (22550, 0, 0), (23425, 0, 0), (22795, 0, 0), (23039, 0, 0), (22794,
  0, 0), (22083, 0, 0), (21941, 0, 0), (21860, 0, 0), (22490, 0, 0), (23181, 0, 0), (22226, 0, 0),
  (22083, 0, 0), (21921, 0, 0)]

theorem chunk2029 : resEqT (outerT3 2 1 1 10 677047194 677018233157020480 677020476190164054
  20333251518 20333251560 gs2029)
    677453697 677423887182963681 677426130881910420 20333851746 20333851785 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
