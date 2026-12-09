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

/-- Prime counts and logarithm checkpoints from `704659758` through `705071796`. -/
def gs2096 : List (ℕ × ℕ × ℕ) := [(20928, 20373255328, 20373255333), (20710, 0, 0), (21374, 0, 0),
  (21382, 0, 0), (21114, 0, 0), (21666, 0, 0), (22674, 0, 0), (22812, 0, 0), (23660, 0, 0), (24222,
  0, 0), (25042, 0, 0), (25346, 0, 0), (23760, 0, 0), (23928, 0, 0), (23776, 0, 0), (23166, 0, 0),
  (23222, 0, 0), (23256, 0, 0)]

theorem chunk2096 : resEqT (outerT3 2 1 1 10 704659758 704639174419106817 704641462563962752
  20373225611 20373225651 gs2096)
    705071796 705048905933758763 705051194734433973 20373810175 20373810214 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
