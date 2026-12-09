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

/-- Prime counts and logarithm checkpoints from `853589958` through `854001852`. -/
def gs2458 : List (ℕ × ℕ × ℕ) := [(25554, 20564991428, 20564991433), (25486, 0, 0), (25788, 0, 0),
  (25926, 0, 0), (25596, 0, 0), (25718, 0, 0), (25192, 0, 0), (25530, 0, 0), (25422, 0, 0), (25502,
  0, 0), (25726, 0, 0), (25914, 0, 0), (25910, 0, 0), (25914, 0, 0), (26796, 0, 0), (25920, 0, 0)]

theorem chunk2458 : resEqT (outerT3 2 1 1 10 853589958 853564258149163007 853566759663477064
  20564961479 20564961512 gs2458)
    854001852 853976343372923249 853978845491847943 20565443903 20565443937 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
