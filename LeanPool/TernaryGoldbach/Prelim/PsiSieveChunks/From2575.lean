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

/-- Prime counts and logarithm checkpoints from `901647652` through `902060271`. -/
def gs2575 : List (ℕ × ℕ × ℕ) := [(16620, 20619752802, 20619752807), (17012, 0, 0), (16909, 0, 0),
  (16867, 0, 0), (16620, 0, 0), (17239, 0, 0), (17136, 0, 0), (17362, 0, 0), (17383, 0, 0), (16971,
  0, 0), (17074, 0, 0), (17259, 0, 0), (16847, 0, 0), (17528, 0, 0), (17631, 0, 0), (17671, 0, 0),
  (18002, 0, 0), (17961, 0, 0), (17919, 0, 0), (17466, 0, 0), (16889, 0, 0), (16661, 0, 0), (16930,
  0, 0), (16662, 0, 0)]

theorem chunk2575 : resEqT (outerT3 2 1 1 10 901647652 901604217615104645 901606781703227131
  20619734353 20619734391 gs2575)
    902060271 902016657912417501 902019222382445142 20620191876 20620191913 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
