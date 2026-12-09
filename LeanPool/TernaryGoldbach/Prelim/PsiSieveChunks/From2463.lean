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

/-- Prime counts and logarithm checkpoints from `855628012` through `856045936`. -/
def gs2463 : List (ℕ × ℕ × ℕ) := [(25098, 20567375604, 20567375609), (25520, 0, 0), (25408, 0, 0),
  (25218, 0, 0), (25646, 0, 0), (25228, 0, 0), (24792, 0, 0), (24806, 0, 0), (24694, 0, 0), (24218,
  0, 0), (23898, 0, 0), (23940, 0, 0), (23800, 0, 0), (24030, 0, 0), (24102, 0, 0), (24000, 0, 0),
  (23526, 0, 0)]

theorem chunk2463 : resEqT (outerT3 2 1 1 10 855628012 855603452584725580 855605957096348989
  20567346258 20567346290 gs2463)
    856045936 856022825470262319 856025330568347648 20567834580 20567834614 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
