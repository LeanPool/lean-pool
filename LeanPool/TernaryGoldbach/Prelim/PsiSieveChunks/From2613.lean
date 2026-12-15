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

/-- Prime counts and logarithm checkpoints from `917227292` through `917636642`. -/
def gs2613 : List (ℕ × ℕ × ℕ) := [(30111, 20636898690, 20636898695), (29573, 0, 0), (30317, 0, 0),
  (30234, 0, 0), (29780, 0, 0), (29099, 0, 0), (29223, 0, 0), (29615, 0, 0), (29182, 0, 0), (29079,
  0, 0), (28191, 0, 0), (27717, 0, 0), (28377, 0, 0), (28852, 0, 0)]

theorem chunk2613 : resEqT (outerT3 2 1 1 10 917227292 917196831575463307 917199412348381535
  20636865849 20636865881 gs2613)
    917636642 917605053524246389 917607634928255280 20637312040 20637312071 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
