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

/-- Prime counts and logarithm checkpoints from `767395160` through `767796350`. -/
def gs2249 : List (ℕ × ℕ × ℕ) := [(10393, 20458525969, 20458525974), (10393, 0, 0), (10885, 0, 0),
  (10414, 0, 0), (10332, 0, 0), (10229, 0, 0), (10353, 0, 0), (10270, 0, 0), (9862, 0, 0), (9841, 0,
  0), (10638, 0, 0), (10885, 0, 0), (10680, 0, 0), (10945, 0, 0), (10639, 0, 0), (10578, 0, 0),
  (10230, 0, 0), (10598, 0, 0), (10291, 0, 0), (10495, 0, 0), (10476, 0, 0), (10393, 0, 0), (10762,
  0, 0), (10762, 0, 0), (10434, 0, 0), (10537, 0, 0), (10802, 0, 0), (10864, 0, 0), (11089, 0, 0),
  (10517, 0, 0), (10700, 0, 0), (10762, 0, 0), (10700, 0, 0), (11028, 0, 0), (10660, 0, 0), (10884,
  0, 0), (10496, 0, 0), (10373, 0, 0)]

theorem chunk2249 : resEqT (outerT3 2 1 1 10 767395160 767350149877250113 767352529140050615
  20458512402 20458512457 gs2249)
    767796350 767751243996662891 767753623529769740 20459035059 20459035112 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
