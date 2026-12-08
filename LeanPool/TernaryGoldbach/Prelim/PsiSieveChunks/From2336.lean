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

/-- Prime counts and logarithm checkpoints from `803037584` through `803441325`. -/
def gs2336 : List (ℕ × ℕ × ℕ) := [(24073, 20503942050, 20503942055), (23170, 0, 0), (22945, 0, 0),
  (23272, 0, 0), (23150, 0, 0), (22802, 0, 0), (23642, 0, 0), (23662, 0, 0), (24052, 0, 0), (23622,
  0, 0), (24298, 0, 0), (24627, 0, 0), (24195, 0, 0), (23745, 0, 0), (24319, 0, 0), (24258, 0, 0),
  (23909, 0, 0)]

theorem chunk2336 : resEqT (outerT3 2 1 1 10 803037584 803004981239882497 803007404231565929
  20503912059 20503912093 gs2336)
    803441325 803408646420711714 803411069995063817 20504414698 20504414735 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
