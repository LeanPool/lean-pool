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

/-- Prime counts and logarithm checkpoints from `897188181` through `897588661`. -/
def gs2564 : List (ℕ × ℕ × ℕ) := [(16101, 20614794131, 20614794136), (15853, 0, 0), (15957, 0, 0),
  (16224, 0, 0), (16266, 0, 0), (16265, 0, 0), (16225, 0, 0), (15750, 0, 0), (15874, 0, 0), (15565,
  0, 0), (16204, 0, 0), (16163, 0, 0), (16286, 0, 0), (15338, 0, 0), (15812, 0, 0), (15503, 0, 0),
  (15318, 0, 0), (14761, 0, 0), (14266, 0, 0), (14678, 0, 0), (13978, 0, 0), (14348, 0, 0), (14163,
  0, 0), (14267, 0, 0), (14905, 0, 0), (14410, 0, 0)]

theorem chunk2564 : resEqT (outerT3 2 1 1 10 897188181 897144376408808318 897146936932186943
  20614776168 20614776209 gs2564)
    897588661 897543544475100814 897546105331938558 20615222445 20615222478 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
