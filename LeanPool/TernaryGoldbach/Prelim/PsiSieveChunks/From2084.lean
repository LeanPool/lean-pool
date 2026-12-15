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

/-- Prime counts and logarithm checkpoints from `699692106` through `700115890`. -/
def gs2084 : List (ℕ × ℕ × ℕ) := [(25486, 20366187369, 20366187374), (25830, 0, 0), (25004, 0, 0),
  (24120, 0, 0), (24322, 0, 0), (24132, 0, 0), (24420, 0, 0), (24650, 0, 0), (25116, 0, 0), (24720,
  0, 0), (24984, 0, 0), (25402, 0, 0), (24800, 0, 0), (25438, 0, 0), (25422, 0, 0), (25220, 0, 0),
  (24718, 0, 0)]

theorem chunk2084 : resEqT (outerT3 2 1 1 10 699692106 699667404950672414 699669684919067029
  20366150928 20366150967 gs2084)
    700115890 700091535980149553 700093816690924225 20366756415 20366756459 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
