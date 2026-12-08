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

/-- Prime counts and logarithm checkpoints from `953467060` through `953873911`. -/
def gs2701 : List (ℕ × ℕ × ℕ) := [(20821, 20675637270, 20675637275), (20780, 0, 0), (20676, 0, 0),
  (21214, 0, 0), (20429, 0, 0), (20180, 0, 0), (20035, 0, 0), (20263, 0, 0), (19953, 0, 0), (20304,
  0, 0), (20883, 0, 0), (20553, 0, 0), (20428, 0, 0), (20904, 0, 0), (20863, 0, 0), (20097, 0, 0),
  (19023, 0, 0), (19994, 0, 0), (19891, 0, 0), (19560, 0, 0)]

theorem chunk2701 : resEqT (outerT3 2 1 1 10 953467060 953426125443712991 953428750772622304
  20675615420 20675615452 gs2701)
    953873911 953831557556316592 953834183304031510 20676042035 20676042068 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
