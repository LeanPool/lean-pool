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

/-- Prime counts and logarithm checkpoints from `736835375` through `737254533`. -/
def gs2174 : List (ℕ × ℕ × ℕ) := [(22807, 20417906003, 20417906008), (22808, 0, 0), (21929, 0, 0),
  (22032, 0, 0), (21950, 0, 0), (21624, 0, 0), (21766, 0, 0), (21583, 0, 0), (22175, 0, 0), (21256,
  0, 0), (21909, 0, 0), (22216, 0, 0), (21787, 0, 0), (21828, 0, 0), (21828, 0, 0), (22522, 0, 0),
  (22502, 0, 0), (22236, 0, 0), (22400, 0, 0)]

theorem chunk2174 : resEqT (outerT3 2 1 1 10 736835375 736803893251957075 736806233981490133
  20417875035 20417875076 gs2174)
    737254533 737222791920941388 737225133265077565 20418443735 20418443774 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
