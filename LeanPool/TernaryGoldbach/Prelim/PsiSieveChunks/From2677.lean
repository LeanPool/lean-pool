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

/-- Prime counts and logarithm checkpoints from `943679644` through `944090157`. -/
def gs2677 : List (ℕ × ℕ × ℕ) := [(18806, 20665317232, 20665317237), (18021, 0, 0), (17959, 0, 0),
  (18475, 0, 0), (18558, 0, 0), (17856, 0, 0), (18289, 0, 0), (18393, 0, 0), (18104, 0, 0), (17917,
  0, 0), (19034, 0, 0), (19571, 0, 0), (19715, 0, 0), (20170, 0, 0), (20481, 0, 0), (21534, 0, 0),
  (21410, 0, 0), (22092, 0, 0), (21349, 0, 0), (21038, 0, 0), (21741, 0, 0)]

theorem chunk2677 : resEqT (outerT3 2 1 1 10 943679644 943637012225084141 943639627283195464
  20665297289 20665297325 gs2677)
    944090157 944050528979728917 944053144454896519 20665732206 20665732244 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
