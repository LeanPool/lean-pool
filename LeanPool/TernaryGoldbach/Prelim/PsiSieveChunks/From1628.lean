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

/-- Prime counts and logarithm checkpoints from `513711580` through `514117362`. -/
def gs1628 : List (ℕ × ℕ × ℕ) := [(11232, 20057194399, 20057194404), (11574, 0, 0), (11693, 0, 0),
  (11835, 0, 0), (11714, 0, 0), (11513, 0, 0), (11092, 0, 0), (10972, 0, 0), (11213, 0, 0), (10711,
  0, 0), (10651, 0, 0), (11272, 0, 0), (11694, 0, 0), (11474, 0, 0), (11674, 0, 0), (11834, 0, 0),
  (11654, 0, 0), (11694, 0, 0), (11574, 0, 0), (11574, 0, 0), (11513, 0, 0), (11574, 0, 0), (11132,
  0, 0), (10471, 0, 0), (10651, 0, 0), (10290, 0, 0), (10651, 0, 0), (10491, 0, 0), (10791, 0, 0),
  (10270, 0, 0), (10331, 0, 0), (10049, 0, 0), (10210, 0, 0), (9708, 0, 0), (9649, 0, 0), (9748, 0,
  0), (9609, 0, 0)]

theorem chunk1628 : resEqT (outerT3 2 1 1 10 513711580 513677482188609061 513679462588188272
  20057172510 20057172564 gs1628)
    514117362 514081461411818504 514083442243414022 20057962101 20057962156 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
