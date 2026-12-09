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

/-- Prime counts and logarithm checkpoints from `837446970` through `837871686`. -/
def gs2419 : List (ℕ × ℕ × ℕ) := [(29001, 20545903127, 20545903132), (28827, 0, 0), (29214, 0, 0),
  (28374, 0, 0), (28320, 0, 0), (28420, 0, 0), (28856, 0, 0), (28228, 0, 0), (28598, 0, 0), (28140,
  0, 0), (27540, 0, 0), (27564, 0, 0), (27564, 0, 0), (28044, 0, 0), (28026, 0, 0)]

theorem chunk2419 : resEqT (outerT3 2 1 1 10 837446970 837418094024223459 837420571577694431
  20545868483 20545868519 gs2419)
    837871686 837844055868374296 837846534123252672 20546375508 20546375546 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
