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

/-- Prime counts and logarithm checkpoints from `512899061` through `513309966`. -/
def gs1626 : List (ℕ × ℕ × ℕ) := [(11713, 20055612456, 20055612461), (10750, 0, 0), (10911, 0, 0),
  (11292, 0, 0), (11452, 0, 0), (11513, 0, 0), (11953, 0, 0), (11934, 0, 0), (11713, 0, 0), (11593,
  0, 0), (11753, 0, 0), (12034, 0, 0), (12255, 0, 0), (12515, 0, 0), (12596, 0, 0), (12636, 0, 0),
  (12254, 0, 0), (12014, 0, 0), (11854, 0, 0), (12074, 0, 0), (12074, 0, 0), (12195, 0, 0), (11814,
  0, 0), (11532, 0, 0), (11333, 0, 0), (11131, 0, 0), (11353, 0, 0), (11512, 0, 0), (11674, 0, 0),
  (11613, 0, 0), (11633, 0, 0), (11693, 0, 0), (11734, 0, 0), (11613, 0, 0), (11192, 0, 0)]

theorem chunk1626 : resEqT (outerT3 2 1 1 10 512899061 512865480026981730 512867459495250401
  20055589593 20055589650 gs1626)
    513309966 513275684942704141 513277664880105632 20056390416 20056390472 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
