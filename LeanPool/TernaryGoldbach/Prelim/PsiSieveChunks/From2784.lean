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

/-- Prime counts and logarithm checkpoints from `987922510` through `988326579`. -/
def gs2784 : List (ℕ × ℕ × ℕ) := [(28790, 20711143960, 20711143965), (28147, 0, 0), (29038, 0, 0),
  (28810, 0, 0), (29473, 0, 0), (29432, 0, 0), (29638, 0, 0), (29039, 0, 0), (29121, 0, 0), (28872,
  0, 0), (28541, 0, 0), (28976, 0, 0), (28335, 0, 0), (27857, 0, 0)]

theorem chunk2784 : resEqT (outerT3 2 1 1 10 987922510 987888437686763840 987891108493962392
  20711114808 20711114836 gs2784)
    988326579 988291686779941923 988294358156281431 20711523732 20711523761 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
