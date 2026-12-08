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

/-- Prime counts and logarithm checkpoints from `737662636` through `738071076`. -/
def gs2176 : List (ℕ × ℕ × ℕ) := [(21441, 20419026208, 20419026213), (21522, 0, 0), (22278, 0, 0),
  (22012, 0, 0), (22483, 0, 0), (21726, 0, 0), (21911, 0, 0), (21584, 0, 0), (21114, 0, 0), (21359,
  0, 0), (21625, 0, 0), (21074, 0, 0), (21359, 0, 0), (20400, 0, 0), (20420, 0, 0), (20808, 0, 0),
  (21625, 0, 0), (21911, 0, 0), (21788, 0, 0)]

theorem chunk2176 : resEqT (outerT3 2 1 1 10 737662636 737629757114077016 737632099071865891
  20418997126 20418997165 gs2176)
    738071076 738038203557459032 738040546098660778 20419550669 20419550706 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
