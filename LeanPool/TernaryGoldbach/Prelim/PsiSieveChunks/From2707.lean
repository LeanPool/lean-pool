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

/-- Prime counts and logarithm checkpoints from `955917017` through `956318232`. -/
def gs2707 : List (ℕ × ℕ × ℕ) := [(21196, 20678203836, 20678203841), (20514, 0, 0), (20099, 0, 0),
  (20783, 0, 0), (20162, 0, 0), (20431, 0, 0), (19955, 0, 0), (19686, 0, 0), (19831, 0, 0), (19914,
  0, 0), (19273, 0, 0), (19459, 0, 0), (19562, 0, 0), (19253, 0, 0), (19459, 0, 0), (19790, 0, 0),
  (20017, 0, 0), (20762, 0, 0), (20700, 0, 0), (20369, 0, 0)]

theorem chunk2707 : resEqT (outerT3 2 1 1 10 955917017 955876377860773409 955879005913909980
  20678181649 20678181682 gs2707)
    956318232 956276690652592231 956279319112413988 20678601278 20678601309 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
