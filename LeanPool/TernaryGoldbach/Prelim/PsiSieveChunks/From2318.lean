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

/-- Prime counts and logarithm checkpoints from `795590532` through `795994212`. -/
def gs2318 : List (ℕ × ℕ × ℕ) := [(25065, 20494626706, 20494626711), (24595, 0, 0), (23713, 0, 0),
  (23938, 0, 0), (22976, 0, 0), (22914, 0, 0), (23303, 0, 0), (23467, 0, 0), (22525, 0, 0), (23385,
  0, 0), (24021, 0, 0), (23693, 0, 0), (24308, 0, 0), (24390, 0, 0), (23795, 0, 0), (23837, 0, 0),
  (23755, 0, 0)]

theorem chunk2318 : resEqT (outerT3 2 1 1 10 795590532 795559185363172883 795561596590395184
  20494595187 20494595223 gs2318)
    795994212 795961601445075496 795964013258767360 20495102455 20495102489 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
