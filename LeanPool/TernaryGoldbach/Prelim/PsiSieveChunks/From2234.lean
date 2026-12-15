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

/-- Prime counts and logarithm checkpoints from `761452372` through `761852632`. -/
def gs2234 : List (ℕ × ℕ × ℕ) := [(15911, 20450759076, 20450759081), (15870, 0, 0), (16177, 0, 0),
  (16321, 0, 0), (16361, 0, 0), (16361, 0, 0), (16075, 0, 0), (16545, 0, 0), (17200, 0, 0), (17875,
  0, 0), (18161, 0, 0), (18263, 0, 0), (18223, 0, 0), (17916, 0, 0), (18304, 0, 0), (18488, 0, 0),
  (18243, 0, 0), (18243, 0, 0), (18080, 0, 0), (18611, 0, 0), (17895, 0, 0), (17589, 0, 0), (17548,
  0, 0)]

theorem chunk2234 : resEqT (outerT3 2 1 1 10 761452372 761413094446467725 761415468221623472
  20450738163 20450738202 gs2234)
    761852632 761814935919197551 761817310144856147 20451263679 20451263716 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
