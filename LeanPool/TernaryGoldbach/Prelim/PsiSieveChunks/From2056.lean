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

/-- Prime counts and logarithm checkpoints from `688150379` through `688562388`. -/
def gs2056 : List (ℕ × ℕ × ℕ) := [(25743, 20349555352, 20349555357), (25870, 0, 0), (25726, 0, 0),
  (25502, 0, 0), (25092, 0, 0), (24898, 0, 0), (25070, 0, 0), (25612, 0, 0), (25770, 0, 0), (25550,
  0, 0), (26364, 0, 0), (26461, 0, 0), (26191, 0, 0), (25785, 0, 0), (26150, 0, 0), (26225, 0, 0)]

theorem chunk2056 : resEqT (outerT3 2 1 1 10 688150379 688123657018403275 688125917903761220
  20349517926 20349517966 gs2056)
    688562388 688536513710420849 688538775355342346 20350116467 20350116507 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
