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

/-- Prime counts and logarithm checkpoints from `777959213` through `778363640`. -/
def gs2275 : List (ℕ × ℕ × ℕ) := [(15457, 20472204521, 20472204526), (15068, 0, 0), (14331, 0, 0),
  (14782, 0, 0), (14802, 0, 0), (15109, 0, 0), (15621, 0, 0), (15375, 0, 0), (15273, 0, 0), (15355,
  0, 0), (14761, 0, 0), (14802, 0, 0), (15007, 0, 0), (15703, 0, 0), (15436, 0, 0), (15314, 0, 0),
  (15028, 0, 0), (14904, 0, 0), (15109, 0, 0), (14885, 0, 0), (14147, 0, 0), (13860, 0, 0), (14393,
  0, 0), (15170, 0, 0), (14864, 0, 0), (14966, 0, 0), (14905, 0, 0)]

theorem chunk2275 : resEqT (outerT3 2 1 1 10 777959213 777918886910494901 777921276187299351
  20472184634 20472184677 gs2275)
    778363640 778322337185144092 778324726841940966 20472704355 20472704399 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
