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

/-- Prime counts and logarithm checkpoints from `963001768` through `963428301`. -/
def gs2724 : List (ℕ × ℕ × ℕ) := [(30036, 20685596993, 20685596998), (30368, 0, 0), (30822, 0, 0),
  (30988, 0, 0), (30864, 0, 0), (31175, 0, 0), (31070, 0, 0), (30534, 0, 0), (30843, 0, 0), (30595,
  0, 0), (30741, 0, 0), (30512, 0, 0), (29231, 0, 0), (28754, 0, 0)]

theorem chunk2724 : resEqT (outerT3 2 1 1 10 963001768 962969740193374975 962972377543706120
  20685565790 20685565821 gs2724)
    963428301 963395701583049420 963398339585331293 20686008613 20686008644 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
