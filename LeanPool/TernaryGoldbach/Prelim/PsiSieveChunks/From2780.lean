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

/-- Prime counts and logarithm checkpoints from `986258121` through `986676593`. -/
def gs2780 : List (ℕ × ℕ × ℕ) := [(27917, 20709456967, 20709456972), (27711, 0, 0), (28310, 0, 0),
  (28270, 0, 0), (27834, 0, 0), (27441, 0, 0), (27524, 0, 0), (27110, 0, 0), (27130, 0, 0), (27400,
  0, 0), (27752, 0, 0), (28166, 0, 0), (28725, 0, 0), (28498, 0, 0), (28684, 0, 0)]

theorem chunk2780 : resEqT (outerT3 2 1 1 10 986258121 986223229470075604 986225897936563448
  20709428648 20709428678 gs2780)
    986676593 986642557998622146 986645227038267069 20709852860 20709852891 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
