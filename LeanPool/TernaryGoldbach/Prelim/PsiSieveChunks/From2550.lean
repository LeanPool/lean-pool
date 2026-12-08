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

/-- Prime counts and logarithm checkpoints from `891472777` through `891874823`. -/
def gs2550 : List (ℕ × ℕ × ℕ) := [(17333, 20608404899, 20608404904), (17208, 0, 0), (17271, 0, 0),
  (16590, 0, 0), (16425, 0, 0), (16632, 0, 0), (16920, 0, 0), (16364, 0, 0), (15931, 0, 0), (15395,
  0, 0), (15848, 0, 0), (16570, 0, 0), (16323, 0, 0), (17147, 0, 0), (16590, 0, 0), (16405, 0, 0),
  (15972, 0, 0), (15746, 0, 0), (15663, 0, 0), (15828, 0, 0), (15169, 0, 0), (14756, 0, 0), (14695,
  0, 0), (14550, 0, 0), (14715, 0, 0)]

theorem chunk2550 : resEqT (outerT3 2 1 1 10 891472777 891430394924853679 891432949941304429
  20608385441 20608385475 gs2550)
    891874823 891828944666262356 891831500032787191 20608836330 20608836367 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
