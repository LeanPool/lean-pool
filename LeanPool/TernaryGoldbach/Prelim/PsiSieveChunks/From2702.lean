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

/-- Prime counts and logarithm checkpoints from `953873911` through `954278269`. -/
def gs2702 : List (ℕ × ℕ × ℕ) := [(19416, 20676062404, 20676062409), (20594, 0, 0), (20821, 0, 0),
  (21008, 0, 0), (21255, 0, 0), (21442, 0, 0), (20863, 0, 0), (21318, 0, 0), (21194, 0, 0), (21008,
  0, 0), (21152, 0, 0), (21421, 0, 0), (21298, 0, 0), (21814, 0, 0), (21835, 0, 0), (22227, 0, 0),
  (21877, 0, 0), (21855, 0, 0), (21960, 0, 0)]

theorem chunk2702 : resEqT (outerT3 2 1 1 10 953873911 953831557556316592 953834183304031510
  20676042035 20676042068 gs2702)
    954278269 954238610736215478 954241236923678507 20676465856 20676465889 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
