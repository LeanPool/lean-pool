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

/-- Prime counts and logarithm checkpoints from `743047246` through `743450526`. -/
def gs2189 : List (ℕ × ℕ × ℕ) := [(26636, 20426306033, 20426306038), (26110, 0, 0), (26288, 0, 0),
  (26700, 0, 0), (26422, 0, 0), (26810, 0, 0), (26806, 0, 0), (27768, 0, 0), (27114, 0, 0), (27060,
  0, 0), (27248, 0, 0), (27647, 0, 0), (26842, 0, 0), (27107, 0, 0), (26722, 0, 0)]

theorem chunk2189 : resEqT (outerT3 2 1 1 10 743047246 743021757919952080 743024108414052503
  20426270171 20426270209 gs2189)
    743450526 743424160449352040 743426511656580369 20426812761 20426812798 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
