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

/-- Prime counts and logarithm checkpoints from `930912481` through `931319750`. -/
def gs2646 : List (ℕ × ℕ × ℕ) := [(22202, 20651699672, 20651699677), (22077, 0, 0), (22532, 0, 0),
  (22201, 0, 0), (21644, 0, 0), (21747, 0, 0), (21830, 0, 0), (21623, 0, 0), (21644, 0, 0), (21375,
  0, 0), (21148, 0, 0), (20364, 0, 0), (20570, 0, 0), (21024, 0, 0), (20859, 0, 0), (21334, 0, 0),
  (20777, 0, 0), (21107, 0, 0), (21211, 0, 0)]

theorem chunk2646 : resEqT (outerT3 2 1 1 10 930912481 930873661494851699 930876261878817277
  20651675812 20651675840 gs2646)
    931319750 931281081860557961 931283682699274796 20652113208 20652113239 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
