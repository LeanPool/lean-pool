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

/-- Prime counts and logarithm checkpoints from `992461989` through `992883301`. -/
def gs2795 : List (ℕ × ℕ × ℕ) := [(28899, 20715728387, 20715728392), (28029, 0, 0), (27698, 0, 0),
  (27905, 0, 0), (28340, 0, 0), (27926, 0, 0), (28174, 0, 0), (28403, 0, 0), (27263, 0, 0), (27201,
  0, 0), (27946, 0, 0), (27761, 0, 0), (27988, 0, 0), (28527, 0, 0), (29252, 0, 0)]

theorem chunk2795 : resEqT (outerT3 2 1 1 10 992461989 992427881655553470 992430558793346590
  20715699255 20715699286 gs2795)
    992883301 992848497245090291 992851174957822090 20716123679 20716123711 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
