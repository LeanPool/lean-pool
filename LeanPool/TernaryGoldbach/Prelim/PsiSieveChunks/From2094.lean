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

/-- Prime counts and logarithm checkpoints from `703829592` through `704249548`. -/
def gs2094 : List (ℕ × ℕ × ℕ) := [(23500, 20372080214, 20372080219), (23846, 0, 0), (24102, 0, 0),
  (23172, 0, 0), (22390, 0, 0), (22706, 0, 0), (22704, 0, 0), (23136, 0, 0), (23664, 0, 0), (24114,
  0, 0), (23724, 0, 0), (24226, 0, 0), (23390, 0, 0), (23400, 0, 0), (23802, 0, 0), (22690, 0, 0),
  (22904, 0, 0), (22486, 0, 0)]

theorem chunk2094 : resEqT (outerT3 2 1 1 10 703829592 703804569315065356 703806856149095941
  20372046808 20372046847 gs2094)
    704249548 704227417350832237 704229704873390425 20372643303 20372643344 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
