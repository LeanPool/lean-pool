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

/-- Prime counts and logarithm checkpoints from `959632894` through `960040761`. -/
def gs2716 : List (ℕ × ℕ × ℕ) := [(26805, 20682089297, 20682089302), (27135, 0, 0), (26971, 0, 0),
  (27446, 0, 0), (27239, 0, 0), (27322, 0, 0), (27074, 0, 0), (26598, 0, 0), (27302, 0, 0), (27136,
  0, 0), (27922, 0, 0), (27384, 0, 0), (27198, 0, 0), (27385, 0, 0), (26950, 0, 0)]

theorem chunk2716 : resEqT (outerT3 2 1 1 10 959632894 959597743232897547 959600375644508497
  20682061352 20682061381 gs2716)
    960040761 960006073082258954 960008706053526822 20682486286 20682486318 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
