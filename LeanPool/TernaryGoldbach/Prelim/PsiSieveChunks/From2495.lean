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

/-- Prime counts and logarithm checkpoints from `868826960` through `869230521`. -/
def gs2495 : List (ℕ × ℕ × ℕ) := [(28488, 20582687324, 20582687329), (28754, 0, 0), (28640, 0, 0),
  (28086, 0, 0), (28530, 0, 0), (28884, 0, 0), (28650, 0, 0), (29506, 0, 0), (29875, 0, 0), (29414,
  0, 0), (28385, 0, 0), (29023, 0, 0), (28838, 0, 0), (28488, 0, 0)]

theorem chunk2495 : resEqT (outerT3 2 1 1 10 868826960 868796496263069243 868799020720589959
  20582654522 20582654555 gs2495)
    869230521 869200435068380436 869202960177242933 20583118903 20583118935 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
