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

/-- Prime counts and logarithm checkpoints from `869230521` through `869632506`. -/
def gs2496 : List (ℕ × ℕ × ℕ) := [(28879, 20583152140, 20583152145), (29476, 0, 0), (29332, 0, 0),
  (29311, 0, 0), (28509, 0, 0), (29271, 0, 0), (29352, 0, 0), (29188, 0, 0), (29209, 0, 0), (28736,
  0, 0), (28467, 0, 0), (27769, 0, 0), (27047, 0, 0), (27439, 0, 0)]

theorem chunk2496 : resEqT (outerT3 2 1 1 10 869230521 869200435068380436 869202960177242933
  20583118903 20583118935 gs2496)
    869632506 869601480733563576 869604006486617810 20583581258 20583581290 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
