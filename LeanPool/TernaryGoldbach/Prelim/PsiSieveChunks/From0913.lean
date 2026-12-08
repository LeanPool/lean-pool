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

/-- Prime counts and logarithm checkpoints from `223074393` through `223476467`. -/
def gs913 : List (ℕ × ℕ × ℕ) := [(10419, 19223062577, 19223062582), (10209, 0, 0), (9862, 0, 0),
  (10131, 0, 0), (9997, 0, 0), (9766, 0, 0), (9958, 0, 0), (10516, 0, 0), (10554, 0, 0), (10843, 0,
  0), (11169, 0, 0), (11131, 0, 0), (11285, 0, 0), (11247, 0, 0), (11362, 0, 0), (11708, 0, 0),
  (11919, 0, 0), (11939, 0, 0), (11997, 0, 0), (12092, 0, 0), (11785, 0, 0), (12554, 0, 0), (12958,
  0, 0), (12497, 0, 0), (12016, 0, 0), (11996, 0, 0), (12132, 0, 0), (11747, 0, 0), (11804, 0, 0),
  (11939, 0, 0), (12305, 0, 0), (12266, 0, 0), (12881, 0, 0), (12574, 0, 0), (12516, 0, 0)]

theorem chunk913 : resEqT (outerT3 2 1 1 10 223074393 223054941563330054 223056255553179756
  19223015814 19223015933 gs913)
    223476467 223459912069105306 223461227150910045 19224816608 19224816739 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
