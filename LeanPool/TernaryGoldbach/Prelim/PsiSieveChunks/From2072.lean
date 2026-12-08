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

/-- Prime counts and logarithm checkpoints from `694724178` through `695136978`. -/
def gs2072 : List (ℕ × ℕ × ℕ) := [(24030, 20359060045, 20359060050), (23194, 0, 0), (23274, 0, 0),
  (23222, 0, 0), (22714, 0, 0), (22256, 0, 0), (21814, 0, 0), (22406, 0, 0), (22714, 0, 0), (22838,
  0, 0), (22698, 0, 0), (22884, 0, 0), (23250, 0, 0), (23400, 0, 0), (22828, 0, 0), (23342, 0, 0),
  (23068, 0, 0), (22868, 0, 0)]

theorem chunk2072 : resEqT (outerT3 2 1 1 10 694724178 694700769695099978 694703041801917307
  20359025439 20359025480 gs2072)
    695136978 695114470782481439 695116743560548954 20359619455 20359619496 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
