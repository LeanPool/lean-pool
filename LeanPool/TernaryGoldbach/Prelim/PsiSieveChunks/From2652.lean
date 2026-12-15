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

/-- Prime counts and logarithm checkpoints from `933365555` through `933780290`. -/
def gs2652 : List (ℕ × ℕ × ℕ) := [(23154, 20654332292, 20654332297), (22927, 0, 0), (22886, 0, 0),
  (22927, 0, 0), (23340, 0, 0), (22679, 0, 0), (23155, 0, 0), (23175, 0, 0), (22844, 0, 0), (22907,
  0, 0), (22845, 0, 0), (22720, 0, 0), (22990, 0, 0), (23423, 0, 0), (23340, 0, 0), (23031, 0, 0),
  (23031, 0, 0), (23361, 0, 0)]

theorem chunk2652 : resEqT (outerT3 2 1 1 10 933365555 933327607455365467 933330210612224284
  20654307474 20654307501 gs2652)
    933780290 933743031770893704 933745635424530141 20654751717 20654751750 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
