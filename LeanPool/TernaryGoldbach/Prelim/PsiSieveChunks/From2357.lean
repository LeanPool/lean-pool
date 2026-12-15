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

/-- Prime counts and logarithm checkpoints from `811688640` through `812108710`. -/
def gs2357 : List (ℕ × ℕ × ℕ) := [(25420, 20514658691, 20514658696), (25278, 0, 0), (24560, 0, 0),
  (25570, 0, 0), (25442, 0, 0), (25596, 0, 0), (25302, 0, 0), (25780, 0, 0), (25560, 0, 0), (26198,
  0, 0), (27756, 0, 0), (27628, 0, 0), (26610, 0, 0), (27566, 0, 0), (27924, 0, 0), (27880, 0, 0)]

theorem chunk2357 : resEqT (outerT3 2 1 1 10 811688640 811663498941163367 811665935263981704
  20514627362 20514627395 gs2357)
    812108710 812081222709472362 812083659692018311 20515144752 20515144787 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
