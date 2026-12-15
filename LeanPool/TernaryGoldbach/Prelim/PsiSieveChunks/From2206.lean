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

/-- Prime counts and logarithm checkpoints from `750031831` through `750439112`. -/
def gs2206 : List (ℕ × ℕ × ℕ) := [(19067, 20435651624, 20435651629), (18904, 0, 0), (18597, 0, 0),
  (18148, 0, 0), (18535, 0, 0), (18455, 0, 0), (17759, 0, 0), (18066, 0, 0), (17718, 0, 0), (17290,
  0, 0), (17003, 0, 0), (17473, 0, 0), (17514, 0, 0), (17576, 0, 0), (17146, 0, 0), (17085, 0, 0),
  (16636, 0, 0), (17105, 0, 0), (17045, 0, 0), (16860, 0, 0), (17576, 0, 0), (17637, 0, 0), (18086,
  0, 0)]

theorem chunk2206 : resEqT (outerT3 2 1 1 10 750031831 749996125376494566 749998486306259103
  20435626185 20435626225 gs2206)
    750439112 750402390809777478 750404752209724721 20436169055 20436169096 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
