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

/-- Prime counts and logarithm checkpoints from `882851922` through `883274357`. -/
def gs2529 : List (ℕ × ℕ × ℕ) := [(24987, 20598696345, 20598696350), (25564, 0, 0), (25069, 0, 0),
  (24658, 0, 0), (24719, 0, 0), (25276, 0, 0), (25419, 0, 0), (24864, 0, 0), (24987, 0, 0), (24926,
  0, 0), (25461, 0, 0), (25997, 0, 0), (24658, 0, 0), (24431, 0, 0), (23854, 0, 0), (23896, 0, 0),
  (23669, 0, 0)]

theorem chunk2529 : resEqT (outerT3 2 1 1 10 882851922 882817483806002531 882820028897263833
  20598668031 20598668062 gs2529)
    883274357 883239596324334435 883242141992818106 20599146403 20599146437 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
