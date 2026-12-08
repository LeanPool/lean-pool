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

/-- Prime counts and logarithm checkpoints from `754523864` through `754929894`. -/
def gs2217 : List (ℕ × ℕ × ℕ) := [(13512, 20441615370, 20441615375), (13921, 0, 0), (14331, 0, 0),
  (14963, 0, 0), (14801, 0, 0), (14432, 0, 0), (14003, 0, 0), (13472, 0, 0), (13267, 0, 0), (13819,
  0, 0), (13819, 0, 0), (14085, 0, 0), (14024, 0, 0), (14473, 0, 0), (14903, 0, 0), (15331, 0, 0),
  (15189, 0, 0), (15332, 0, 0), (15189, 0, 0), (15046, 0, 0), (14882, 0, 0), (14045, 0, 0), (14166,
  0, 0), (14351, 0, 0), (14555, 0, 0), (14924, 0, 0), (15679, 0, 0), (15516, 0, 0)]

theorem chunk2217 : resEqT (outerT3 2 1 1 10 754523864 754482439557775457 754484805404276961
  20441597443 20441597486 gs2217)
    754929894 754889825313575320 754892191543972913 20442135429 20442135465 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
