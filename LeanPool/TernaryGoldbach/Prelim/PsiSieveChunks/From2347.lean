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

/-- Prime counts and logarithm checkpoints from `807565332` through `807972462`. -/
def gs2347 : List (ℕ × ℕ × ℕ) := [(26250, 20509567018, 20509567023), (26194, 0, 0), (26862, 0, 0),
  (26630, 0, 0), (27694, 0, 0), (27500, 0, 0), (27538, 0, 0), (27612, 0, 0), (27240, 0, 0), (27486,
  0, 0), (27638, 0, 0), (27070, 0, 0), (27212, 0, 0), (27228, 0, 0), (26976, 0, 0)]

theorem chunk2347 : resEqT (outerT3 2 1 1 10 807565332 807540060663654025 807542490679820504
  20509534499 20509534535 gs2347)
    807972462 807945887496486926 807948318178082285 20510038517 20510038551 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
