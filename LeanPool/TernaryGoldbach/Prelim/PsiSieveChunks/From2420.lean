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

/-- Prime counts and logarithm checkpoints from `837871686` through `838287388`. -/
def gs2420 : List (ℕ × ℕ × ℕ) := [(28476, 20546409510, 20546409515), (28164, 0, 0), (27672, 0, 0),
  (27022, 0, 0), (27188, 0, 0), (27102, 0, 0), (27160, 0, 0), (26186, 0, 0), (25212, 0, 0), (25444,
  0, 0), (25364, 0, 0), (24844, 0, 0), (24840, 0, 0), (23718, 0, 0), (23582, 0, 0), (23728, 0, 0)]

theorem chunk2420 : resEqT (outerT3 2 1 1 10 837871686 837844055868374296 837846534123252672
  20546375508 20546375546 gs2420)
    838287388 838264069636870268 838266548527974659 20546871527 20546871561 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
