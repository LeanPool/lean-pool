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

/-- Prime counts and logarithm checkpoints from `952656609` through `953064126`. -/
def gs2699 : List (ℕ × ℕ × ℕ) := [(18174, 20674784145, 20674784150), (17657, 0, 0), (17677, 0, 0),
  (17864, 0, 0), (18422, 0, 0), (18566, 0, 0), (18877, 0, 0), (18794, 0, 0), (19105, 0, 0), (19124,
  0, 0), (18774, 0, 0), (18732, 0, 0), (18401, 0, 0), (18236, 0, 0), (18526, 0, 0), (18112, 0, 0),
  (18298, 0, 0), (18050, 0, 0), (18360, 0, 0), (19249, 0, 0), (19476, 0, 0), (19043, 0, 0)]

theorem chunk2699 : resEqT (outerT3 2 1 1 10 952656609 952613053303853779 952615677833966921
  20674765054 20674765085 gs2699)
    953064126 953021487321887615 953024112236627383 20675192731 20675192764 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
