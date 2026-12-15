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

/-- Prime counts and logarithm checkpoints from `522658389` through `523060244`. -/
def gs1652 : List (ℕ × ℕ × ℕ) := [(9917, 20074457604, 20074457609), (9938, 0, 0), (9877, 0, 0),
  (10138, 0, 0), (10700, 0, 0), (10820, 0, 0), (10701, 0, 0), (10479, 0, 0), (10479, 0, 0), (10560,
  0, 0), (10600, 0, 0), (10961, 0, 0), (10861, 0, 0), (10741, 0, 0), (10981, 0, 0), (10981, 0, 0),
  (11162, 0, 0), (10881, 0, 0), (11142, 0, 0), (11584, 0, 0), (12126, 0, 0), (11423, 0, 0), (11061,
  0, 0), (11062, 0, 0), (10781, 0, 0), (11303, 0, 0), (11041, 0, 0), (11343, 0, 0), (10861, 0, 0),
  (10801, 0, 0), (10640, 0, 0), (10861, 0, 0), (10540, 0, 0), (10841, 0, 0), (11464, 0, 0), (11302,
  0, 0), (10902, 0, 0)]

theorem chunk1652 : resEqT (outerT3 2 1 1 10 522658389 522622583354563699 522624572959904519
  20074438602 20074438658 gs1652)
    523060244 523025324224006952 523027314247227756 20075207173 20075207233 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
