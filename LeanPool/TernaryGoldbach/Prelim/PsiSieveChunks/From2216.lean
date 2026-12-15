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

/-- Prime counts and logarithm checkpoints from `754120951` through `754523864`. -/
def gs2216 : List (ℕ × ℕ × ℕ) := [(13349, 20441081024, 20441081029), (13430, 0, 0), (13287, 0, 0),
  (13880, 0, 0), (13471, 0, 0), (13717, 0, 0), (13655, 0, 0), (13532, 0, 0), (13370, 0, 0), (13471,
  0, 0), (13410, 0, 0), (13532, 0, 0), (13717, 0, 0), (13246, 0, 0), (13451, 0, 0), (13042, 0, 0),
  (13288, 0, 0), (12939, 0, 0), (12715, 0, 0), (12511, 0, 0), (13206, 0, 0), (13655, 0, 0), (13267,
  0, 0), (14166, 0, 0), (14146, 0, 0), (13983, 0, 0), (13410, 0, 0), (13287, 0, 0), (13431, 0, 0),
  (13349, 0, 0)]

theorem chunk2216 : resEqT (outerT3 2 1 1 10 754120951 754079377580693456 754081743075537886
  20441063301 20441063349 gs2216)
    754523864 754482439557775457 754484805404276961 20441597443 20441597486 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
