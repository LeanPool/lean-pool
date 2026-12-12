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

/-- Prime counts and logarithm checkpoints from `936257587` through `936678582`. -/
def gs2659 : List (ℕ × ℕ × ℕ) := [(26876, 20657429899, 20657429904), (26753, 0, 0), (26607, 0, 0),
  (27847, 0, 0), (28199, 0, 0), (27661, 0, 0), (26773, 0, 0), (26567, 0, 0), (26277, 0, 0), (25823,
  0, 0), (25720, 0, 0), (25203, 0, 0), (25823, 0, 0), (24873, 0, 0), (24955, 0, 0), (25038, 0, 0)]

theorem chunk2659 : resEqT (outerT3 2 1 1 10 936257587 936223267322436832 936225874204056691
  20657401182 20657401211 gs2659)
    936678582 936643050653452880 936645658107094899 20657850736 20657850767 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
