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

/-- Prime counts and logarithm checkpoints from `742624696` through `743047246`. -/
def gs2188 : List (ℕ × ℕ × ℕ) := [(24576, 20425734446, 20425734451), (24590, 0, 0), (24010, 0, 0),
  (24284, 0, 0), (24636, 0, 0), (25290, 0, 0), (24726, 0, 0), (25032, 0, 0), (25456, 0, 0), (24860,
  0, 0), (25374, 0, 0), (24972, 0, 0), (24916, 0, 0), (24660, 0, 0), (24348, 0, 0), (24960, 0, 0),
  (25860, 0, 0)]

theorem chunk2188 : resEqT (outerT3 2 1 1 10 742624696 742601187218803501 742603537023407265
  20425701336 20425701373 gs2188)
    743047246 743021757919952080 743024108414052503 20426270171 20426270209 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
