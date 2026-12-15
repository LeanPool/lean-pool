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

/-- Prime counts and logarithm checkpoints from `873777352` through `874188374`. -/
def gs2507 : List (ℕ × ℕ × ℕ) := [(29726, 20588370172, 20588370177), (28414, 0, 0), (29306, 0, 0),
  (29778, 0, 0), (28846, 0, 0), (28998, 0, 0), (28616, 0, 0), (29154, 0, 0), (30156, 0, 0), (29392,
  0, 0), (29793, 0, 0), (29489, 0, 0), (30055, 0, 0), (29299, 0, 0)]

theorem chunk2507 : resEqT (outerT3 2 1 1 10 873777352 873748271999494940 873750804320321149
  20588336140 20588336174 gs2507)
    874188374 874159034246361872 874161567237752172 20588806426 20588806458 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
