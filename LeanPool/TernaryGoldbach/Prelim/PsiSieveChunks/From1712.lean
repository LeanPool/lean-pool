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

/-- Prime counts and logarithm checkpoints from `547010015` through `547423263`. -/
def gs1712 : List (ℕ × ℕ × ℕ) := [(9678, 20119995359, 20119995364), (9799, 0, 0), (10040, 0, 0),
  (9779, 0, 0), (9758, 0, 0), (9819, 0, 0), (10181, 0, 0), (10825, 0, 0), (11349, 0, 0), (11911, 0,
  0), (11731, 0, 0), (11569, 0, 0), (11389, 0, 0), (11388, 0, 0), (11711, 0, 0), (11710, 0, 0),
  (11912, 0, 0), (11872, 0, 0), (12012, 0, 0), (12415, 0, 0), (12314, 0, 0), (12616, 0, 0), (11992,
  0, 0), (12314, 0, 0), (12637, 0, 0), (12596, 0, 0), (12555, 0, 0), (12315, 0, 0), (12998, 0, 0),
  (13079, 0, 0), (12636, 0, 0), (13119, 0, 0), (13361, 0, 0), (14266, 0, 0), (13602, 0, 0)]

theorem chunk1712 : resEqT (outerT3 2 1 1 10 547010015 546972916723983542 546974937711743722
  20119977641 20119977699 gs1712)
    547423263 547389971208211328 547391992648011279 20120732823 20120732878 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
