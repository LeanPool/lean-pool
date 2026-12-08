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

/-- Prime counts and logarithm checkpoints from `896774929` through `897188181`. -/
def gs2563 : List (ℕ × ℕ × ℕ) := [(15977, 20614333287, 20614333292), (15832, 0, 0), (15626, 0, 0),
  (15750, 0, 0), (15379, 0, 0), (15997, 0, 0), (15915, 0, 0), (15853, 0, 0), (15791, 0, 0), (16348,
  0, 0), (16039, 0, 0), (15750, 0, 0), (15708, 0, 0), (15874, 0, 0), (15544, 0, 0), (15503, 0, 0),
  (15667, 0, 0), (15730, 0, 0), (15544, 0, 0), (15750, 0, 0), (16183, 0, 0), (16348, 0, 0), (16286,
  0, 0), (16265, 0, 0), (16390, 0, 0), (16203, 0, 0)]

theorem chunk2563 : resEqT (outerT3 2 1 1 10 896774929 896731013710313080 896733573877819886
  20614315456 20614315489 gs2563)
    897188181 897144376408808318 897146936932186943 20614776168 20614776209 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
