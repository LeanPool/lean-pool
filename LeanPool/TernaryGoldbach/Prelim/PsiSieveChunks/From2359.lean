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

/-- Prime counts and logarithm checkpoints from `812512786` through `812932959`. -/
def gs2359 : List (ℕ × ℕ × ℕ) := [(27332, 20515675844, 20515675849), (27282, 0, 0), (27166, 0, 0),
  (28394, 0, 0), (29023, 0, 0), (28026, 0, 0), (28251, 0, 0), (28251, 0, 0), (28334, 0, 0), (27533,
  0, 0), (27759, 0, 0), (28067, 0, 0), (28539, 0, 0), (28108, 0, 0), (28108, 0, 0)]

theorem chunk2359 : resEqT (outerT3 2 1 1 10 812512786 812486216754100271 812488654391977744
  20515642192 20515642227 gs2359)
    812932959 812904679252865195 812907117594272950 20516159186 20516159221 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
