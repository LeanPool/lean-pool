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

/-- Prime counts and logarithm checkpoints from `962583601` through `963001768`. -/
def gs2723 : List (ℕ × ℕ × ℕ) := [(29022, 20685161626, 20685161631), (30119, 0, 0), (30346, 0, 0),
  (29663, 0, 0), (30057, 0, 0), (30139, 0, 0), (29209, 0, 0), (29250, 0, 0), (30098, 0, 0), (30036,
  0, 0), (30140, 0, 0), (30119, 0, 0), (29870, 0, 0), (30099, 0, 0)]

theorem chunk2723 : resEqT (outerT3 2 1 1 10 962583601 962550572610661190 962553209331965052
  20685131463 20685131494 gs2723)
    963001768 962969740193374975 962972377543706120 20685565790 20685565821 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
