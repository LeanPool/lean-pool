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

/-- Prime counts and logarithm checkpoints from `874188374` through `874603215`. -/
def gs2508 : List (ℕ × ℕ × ℕ) := [(29474, 20588840154, 20588840159), (30071, 0, 0), (29443, 0, 0),
  (29258, 0, 0), (29299, 0, 0), (29553, 0, 0), (29786, 0, 0), (29748, 0, 0), (29798, 0, 0), (29464,
  0, 0), (29628, 0, 0), (29926, 0, 0), (29641, 0, 0), (29752, 0, 0)]

theorem chunk2508 : resEqT (outerT3 2 1 1 10 874188374 874159034246361872 874161567237752172
  20588806426 20588806458 gs2508)
    874603215 874573717834421634 874576251508737361 20589280857 20589280891 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
