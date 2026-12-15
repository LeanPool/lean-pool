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

/-- Prime counts and logarithm checkpoints from `985844070` through `986258121`. -/
def gs2779 : List (ℕ × ℕ × ℕ) := [(27191, 20709036335, 20709036340), (27523, 0, 0), (27379, 0, 0),
  (27088, 0, 0), (27088, 0, 0), (27648, 0, 0), (27875, 0, 0), (28580, 0, 0), (27585, 0, 0), (27814,
  0, 0), (28041, 0, 0), (27337, 0, 0), (27275, 0, 0), (27855, 0, 0), (27772, 0, 0)]

theorem chunk2779 : resEqT (outerT3 2 1 1 10 985844070 985808465519560295 985811133425000559
  20709008741 20709008773 gs2779)
    986258121 986223229470075604 986225897936563448 20709428648 20709428678 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
