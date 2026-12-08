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

/-- Prime counts and logarithm checkpoints from `290689635` through `291090339`. -/
def gs1081 : List (ℕ × ℕ × ℕ) := [(10933, 19487804317, 19487804322), (11089, 0, 0), (11109, 0, 0),
  (11401, 0, 0), (11732, 0, 0), (11966, 0, 0), (11928, 0, 0), (11869, 0, 0), (11869, 0, 0), (11518,
  0, 0), (11732, 0, 0), (11694, 0, 0), (11830, 0, 0), (12200, 0, 0), (12317, 0, 0), (12474, 0, 0),
  (12726, 0, 0), (12824, 0, 0), (12942, 0, 0), (12999, 0, 0), (13019, 0, 0), (13039, 0, 0), (13311,
  0, 0), (13370, 0, 0), (13078, 0, 0), (13273, 0, 0), (13526, 0, 0), (13701, 0, 0), (13331, 0, 0),
  (13488, 0, 0), (14149, 0, 0), (14267, 0, 0)]

theorem chunk1081 : resEqT (outerT3 2 1 1 10 290689635 290666469103914310 290667969984256915
  19487766659 19487766754 gs1081)
    291090339 291069977109189960 291071478886116016 19489144175 19489144268 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
