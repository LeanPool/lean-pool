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

/-- Prime counts and logarithm checkpoints from `841163488` through `841578838`. -/
def gs2428 : List (ℕ × ℕ × ℕ) := [(25208, 20550326561, 20550326566), (25650, 0, 0), (25270, 0, 0),
  (25712, 0, 0), (27202, 0, 0), (28256, 0, 0), (27934, 0, 0), (28986, 0, 0), (28676, 0, 0), (28980,
  0, 0), (29445, 0, 0), (28731, 0, 0), (28984, 0, 0), (28394, 0, 0), (27922, 0, 0)]

theorem chunk2428 : resEqT (outerT3 2 1 1 10 841163488 841138485931289876 841140969074382526
  20550296580 20550296612 gs2428)
    841578838 841551325492536187 841553809298911530 20550790239 20550790272 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
