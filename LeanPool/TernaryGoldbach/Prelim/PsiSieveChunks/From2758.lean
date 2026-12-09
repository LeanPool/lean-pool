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

/-- Prime counts and logarithm checkpoints from `977155438` through `977565172`. -/
def gs2758 : List (ℕ × ℕ × ℕ) := [(25772, 20700182666, 20700182671), (25897, 0, 0), (25731, 0, 0),
  (25856, 0, 0), (26600, 0, 0), (26415, 0, 0), (26538, 0, 0), (25400, 0, 0), (25442, 0, 0), (25069,
  0, 0), (24820, 0, 0), (24759, 0, 0), (24965, 0, 0), (25276, 0, 0), (25628, 0, 0), (25566, 0, 0)]

theorem chunk2758 : resEqT (outerT3 2 1 1 10 977155438 977118691770349723 977121349283790674
  20700156278 20700156311 gs2758)
    977565172 977528931370308724 977531589403523422 20700575504 20700575534 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
