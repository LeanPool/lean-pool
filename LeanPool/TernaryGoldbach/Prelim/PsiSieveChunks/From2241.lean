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

/-- Prime counts and logarithm checkpoints from `764322198` through `764729712`. -/
def gs2241 : List (ℕ × ℕ × ℕ) := [(15321, 20454520026, 20454520031), (15730, 0, 0), (15689, 0, 0),
  (15342, 0, 0), (14850, 0, 0), (14483, 0, 0), (14543, 0, 0), (14728, 0, 0), (14155, 0, 0), (14483,
  0, 0), (14994, 0, 0), (14584, 0, 0), (13849, 0, 0), (13643, 0, 0), (14422, 0, 0), (14339, 0, 0),
  (14053, 0, 0), (13726, 0, 0), (13807, 0, 0), (13583, 0, 0), (13807, 0, 0), (13399, 0, 0), (13275,
  0, 0), (12928, 0, 0), (12765, 0, 0), (12743, 0, 0), (12499, 0, 0), (12805, 0, 0), (12969, 0, 0)]

theorem chunk2241 : resEqT (outerT3 2 1 1 10 764322198 764282226693190831 764284603865187882
  20454499964 20454500004 gs2241)
    764729712 764687762718081710 764690140256250701 20455032991 20455033033 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
