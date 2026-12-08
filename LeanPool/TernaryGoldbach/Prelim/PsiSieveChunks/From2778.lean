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

/-- Prime counts and logarithm checkpoints from `985417559` through `985844070`. -/
def gs2778 : List (ℕ × ℕ × ℕ) := [(28289, 20708604732, 20708604737), (28475, 0, 0), (28082, 0, 0),
  (27564, 0, 0), (28475, 0, 0), (28165, 0, 0), (29138, 0, 0), (28455, 0, 0), (28952, 0, 0), (29863,
  0, 0), (29449, 0, 0), (28641, 0, 0), (28061, 0, 0), (27689, 0, 0), (27213, 0, 0)]

theorem chunk2778 : resEqT (outerT3 2 1 1 10 985417559 985383065816585201 985385733128797013
  20708576013 20708576043 gs2778)
    985844070 985808465519560295 985811133425000559 20709008741 20709008773 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
