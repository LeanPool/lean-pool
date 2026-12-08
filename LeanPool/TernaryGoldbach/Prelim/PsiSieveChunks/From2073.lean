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

/-- Prime counts and logarithm checkpoints from `695136978` through `695556136`. -/
def gs2073 : List (ℕ × ℕ × ℕ) := [(22834, 20359652320, 20359652325), (23274, 0, 0), (23484, 0, 0),
  (23220, 0, 0), (23640, 0, 0), (22830, 0, 0), (22370, 0, 0), (22300, 0, 0), (22148, 0, 0), (21960,
  0, 0), (21580, 0, 0), (21242, 0, 0), (20890, 0, 0), (20786, 0, 0), (21306, 0, 0), (21964, 0, 0),
  (21216, 0, 0), (21464, 0, 0), (20650, 0, 0)]

theorem chunk2073 : resEqT (outerT3 2 1 1 10 695136978 695114470782481439 695116743560548954
  20359619455 20359619496 gs2073)
    695556136 695535839388262865 695538112824423363 20360222259 20360222301 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
