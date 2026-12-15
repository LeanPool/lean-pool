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

/-- Prime counts and logarithm checkpoints from `920949528` through `921361782`. -/
def gs2622 : List (ℕ × ℕ × ℕ) := [(27622, 20640945781, 20640945786), (27198, 0, 0), (26694, 0, 0),
  (26114, 0, 0), (26620, 0, 0), (26396, 0, 0), (26790, 0, 0), (26926, 0, 0), (26718, 0, 0), (27182,
  0, 0), (28008, 0, 0), (28764, 0, 0), (29068, 0, 0), (28730, 0, 0), (29424, 0, 0)]

theorem chunk2622 : resEqT (outerT3 2 1 1 10 920949528 920922046236347051 920924632527304606
  20640915777 20640915808 gs2622)
    921361782 921332804590487936 921335391476199478 20641363314 20641363347 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
