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

/-- Prime counts and logarithm checkpoints from `820821642` through `821231820`. -/
def gs2379 : List (ℕ × ℕ × ℕ) := [(25674, 20525847674, 20525847679), (25672, 0, 0), (24930, 0, 0),
  (24804, 0, 0), (24506, 0, 0), (24388, 0, 0), (23156, 0, 0), (23118, 0, 0), (23412, 0, 0), (22914,
  0, 0), (23250, 0, 0), (23574, 0, 0), (22920, 0, 0), (23836, 0, 0), (24836, 0, 0), (24828, 0, 0),
  (24360, 0, 0)]

theorem chunk2379 : resEqT (outerT3 2 1 1 10 820821642 820795939277176916 820798389894269801
  20525816380 20525816414 gs2379)
    821231820 821207856053543190 821210307261559526 20526315973 20526316008 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
