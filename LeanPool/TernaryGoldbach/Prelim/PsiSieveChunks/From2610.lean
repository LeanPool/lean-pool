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

/-- Prime counts and logarithm checkpoints from `915977217` through `916389076`. -/
def gs2610 : List (ℕ × ℕ × ℕ) := [(28767, 20635533453, 20635533458), (28210, 0, 0), (28251, 0, 0),
  (28622, 0, 0), (29118, 0, 0), (30686, 0, 0), (29923, 0, 0), (30106, 0, 0), (29630, 0, 0), (29976,
  0, 0), (29422, 0, 0), (29522, 0, 0), (29932, 0, 0), (29694, 0, 0)]

theorem chunk2610 : resEqT (outerT3 2 1 1 10 915977217 915945454399945554 915948033202244486
  20635502034 20635502066 gs2610)
    916389076 916359819468122145 916362398915834039 20635951573 20635951604 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
