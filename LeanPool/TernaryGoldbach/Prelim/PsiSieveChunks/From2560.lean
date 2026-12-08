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

/-- Prime counts and logarithm checkpoints from `895543328` through `895958924`. -/
def gs2560 : List (ℕ × ℕ × ℕ) := [(17378, 20612960565, 20612960570), (17624, 0, 0), (18882, 0, 0),
  (18078, 0, 0), (17563, 0, 0), (17295, 0, 0), (17378, 0, 0), (17686, 0, 0), (17110, 0, 0), (16305,
  0, 0), (16285, 0, 0), (16409, 0, 0), (16573, 0, 0), (16718, 0, 0), (16986, 0, 0), (17171, 0, 0),
  (17151, 0, 0), (17481, 0, 0), (17769, 0, 0), (17192, 0, 0), (17254, 0, 0), (17439, 0, 0), (17996,
  0, 0), (17873, 0, 0)]

theorem chunk2560 : resEqT (outerT3 2 1 1 10 895543328 895500854781750982 895503413822720969
  20612941142 20612941180 gs2560)
    895958924 895917013946377742 895919573378404504 20613405107 20613405145 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
