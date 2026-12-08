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

/-- Prime counts and logarithm checkpoints from `856045936` through `856460112`. -/
def gs2464 : List (ℕ × ℕ × ℕ) := [(23432, 20567861966, 20567861971), (22620, 0, 0), (23058, 0, 0),
  (23526, 0, 0), (24594, 0, 0), (24730, 0, 0), (24510, 0, 0), (24726, 0, 0), (24488, 0, 0), (24742,
  0, 0), (24516, 0, 0), (25088, 0, 0), (24732, 0, 0), (24564, 0, 0), (25020, 0, 0), (24988, 0, 0),
  (24842, 0, 0)]

theorem chunk2464 : resEqT (outerT3 2 1 1 10 856045936 856022825470262319 856025330568347648
  20567834580 20567834614 gs2464)
    856460112 856435688187116796 856438193857148743 20568318286 20568318321 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
