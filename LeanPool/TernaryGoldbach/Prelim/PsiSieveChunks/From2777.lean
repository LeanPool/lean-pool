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

/-- Prime counts and logarithm checkpoints from `985007190` through `985417559`. -/
def gs2777 : List (ℕ × ℕ × ℕ) := [(28537, 20708188467, 20708188472), (28122, 0, 0), (27833, 0, 0),
  (27108, 0, 0), (26673, 0, 0), (26570, 0, 0), (27004, 0, 0), (26984, 0, 0), (26818, 0, 0), (27046,
  0, 0), (26446, 0, 0), (26673, 0, 0), (27750, 0, 0), (28164, 0, 0), (28641, 0, 0)]

theorem chunk2777 : resEqT (outerT3 2 1 1 10 985007190 984972957555356867 984975624317004290
  20708159484 20708159514 gs2777)
    985417559 985383065816585201 985385733128797013 20708576013 20708576043 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
