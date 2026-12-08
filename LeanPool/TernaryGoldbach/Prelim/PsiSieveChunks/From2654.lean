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

/-- Prime counts and logarithm checkpoints from `934195550` through `934610365`. -/
def gs2654 : List (ℕ × ℕ × ℕ) := [(23631, 20655221635, 20655221640), (24002, 0, 0), (23279, 0, 0),
  (22907, 0, 0), (23631, 0, 0), (23568, 0, 0), (22619, 0, 0), (22329, 0, 0), (22205, 0, 0), (22061,
  0, 0), (21751, 0, 0), (22164, 0, 0), (22721, 0, 0), (23053, 0, 0), (23258, 0, 0), (23672, 0, 0),
  (23838, 0, 0), (24126, 0, 0)]

theorem chunk2654 : resEqT (outerT3 2 1 1 10 934195550 934158051885461747 934160656066012964
  20655196327 20655196359 gs2654)
    934610365 934573370150799765 934575974828024154 20655640263 20655640295 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
