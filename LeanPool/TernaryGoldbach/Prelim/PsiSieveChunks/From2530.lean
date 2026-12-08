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

/-- Prime counts and logarithm checkpoints from `883274357` through `883693898`. -/
def gs2530 : List (ℕ × ℕ × ℕ) := [(24679, 20599174358, 20599174363), (24225, 0, 0), (23814, 0, 0),
  (23751, 0, 0), (23628, 0, 0), (23917, 0, 0), (24081, 0, 0), (24061, 0, 0), (23690, 0, 0), (23793,
  0, 0), (23134, 0, 0), (22866, 0, 0), (22908, 0, 0), (21774, 0, 0), (21836, 0, 0), (22125, 0, 0),
  (22475, 0, 0), (22784, 0, 0)]

theorem chunk2530 : resEqT (outerT3 2 1 1 10 883274357 883239596324334435 883242141992818106
  20599146403 20599146437 gs2530)
    883693898 883657063178649260 883659609382743850 20599621274 20599621307 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
