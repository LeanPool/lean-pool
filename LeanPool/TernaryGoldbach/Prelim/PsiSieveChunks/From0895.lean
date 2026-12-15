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

/-- Prime counts and logarithm checkpoints from `216534578` through `216938008`. -/
def gs895 : List (ℕ × ℕ × ℕ) := [(12956, 19193320635, 19193320640), (13129, 0, 0), (12880, 0, 0),
  (12994, 0, 0), (12688, 0, 0), (12746, 0, 0), (12246, 0, 0), (11670, 0, 0), (11652, 0, 0), (11901,
  0, 0), (11805, 0, 0), (11690, 0, 0), (11670, 0, 0), (11690, 0, 0), (10903, 0, 0), (10903, 0, 0),
  (11210, 0, 0), (11306, 0, 0), (11402, 0, 0), (11230, 0, 0), (11421, 0, 0), (11114, 0, 0), (10558,
  0, 0), (10059, 0, 0), (10577, 0, 0), (10481, 0, 0), (10692, 0, 0), (11037, 0, 0), (11172, 0, 0),
  (10808, 0, 0), (11230, 0, 0), (11018, 0, 0), (11460, 0, 0), (11422, 0, 0), (11710, 0, 0)]

theorem chunk895 : resEqT (outerT3 2 1 1 10 216534578 216518104210553665 216519403416300080
  19193260734 19193260877 gs895)
    216938008 216920126066346427 216921426391823236 19195122124 19195122263 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
