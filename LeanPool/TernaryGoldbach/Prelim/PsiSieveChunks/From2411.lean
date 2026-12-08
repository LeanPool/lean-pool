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

/-- Prime counts and logarithm checkpoints from `834137260` through `834557596`. -/
def gs2411 : List (ℕ × ℕ × ℕ) := [(27536, 20541941535, 20541941540), (28792, 0, 0), (29369, 0, 0),
  (28801, 0, 0), (29273, 0, 0), (28514, 0, 0), (28223, 0, 0), (28520, 0, 0), (27300, 0, 0), (27994,
  0, 0), (27506, 0, 0), (27432, 0, 0), (26776, 0, 0), (27396, 0, 0), (26904, 0, 0)]

theorem chunk2411 : resEqT (outerT3 2 1 1 10 834137260 834109914310625275 834112386584097188
  20541908510 20541908545 gs2411)
    834557596 834531089901054111 834533562863856457 20542412300 20542412334 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
