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

/-- Prime counts and logarithm checkpoints from `795994212` through `796412351`. -/
def gs2319 : List (ℕ × ℕ × ℕ) := [(23816, 20495132389, 20495132394), (23631, 0, 0), (23591, 0, 0),
  (23755, 0, 0), (23324, 0, 0), (23571, 0, 0), (24246, 0, 0), (23694, 0, 0), (23365, 0, 0), (23263,
  0, 0), (22894, 0, 0), (22813, 0, 0), (22709, 0, 0), (22136, 0, 0), (22280, 0, 0), (22217, 0, 0),
  (23325, 0, 0), (23509, 0, 0)]

theorem chunk2319 : resEqT (outerT3 2 1 1 10 795994212 795961601445075496 795964013258767360
  20495102455 20495102489 gs2319)
    796412351 796379358183978743 796381770593064522 20495627619 20495627656 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
