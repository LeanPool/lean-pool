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

/-- Prime counts and logarithm checkpoints from `767796350` through `768196548`. -/
def gs2250 : List (ℕ × ℕ × ℕ) := [(10312, 20459048515, 20459048520), (11130, 0, 0), (10905, 0, 0),
  (11130, 0, 0), (10905, 0, 0), (10639, 0, 0), (10128, 0, 0), (10598, 0, 0), (10169, 0, 0), (10762,
  0, 0), (11007, 0, 0), (10721, 0, 0), (10885, 0, 0), (10987, 0, 0), (11498, 0, 0), (11785, 0, 0),
  (11499, 0, 0), (11519, 0, 0), (11539, 0, 0), (11130, 0, 0), (11028, 0, 0), (11335, 0, 0), (10987,
  0, 0), (11355, 0, 0), (11090, 0, 0), (10987, 0, 0), (11151, 0, 0), (10864, 0, 0), (10721, 0, 0),
  (11090, 0, 0), (11294, 0, 0), (11621, 0, 0), (11949, 0, 0), (11867, 0, 0), (11703, 0, 0), (11908,
  0, 0)]

theorem chunk2250 : resEqT (outerT3 2 1 1 10 767796350 767751243996662891 767753623529769740
  20459035059 20459035112 gs2250)
    768196548 768152818905594790 768155198723675369 20459556155 20459556202 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
