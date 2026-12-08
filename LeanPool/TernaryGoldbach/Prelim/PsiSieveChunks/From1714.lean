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

/-- Prime counts and logarithm checkpoints from `547827694` through `548240349`. -/
def gs1714 : List (ℕ × ℕ × ℕ) := [(13160, 20121495388, 20121495393), (12858, 0, 0), (12456, 0, 0),
  (12214, 0, 0), (12878, 0, 0), (12356, 0, 0), (12154, 0, 0), (11892, 0, 0), (11872, 0, 0), (12275,
  0, 0), (12174, 0, 0), (11530, 0, 0), (11772, 0, 0), (12013, 0, 0), (12315, 0, 0), (12939, 0, 0),
  (13764, 0, 0), (13663, 0, 0), (13764, 0, 0), (13603, 0, 0), (13362, 0, 0), (13723, 0, 0), (13563,
  0, 0), (13905, 0, 0), (13865, 0, 0), (13502, 0, 0), (13261, 0, 0), (12738, 0, 0), (13181, 0, 0),
  (12959, 0, 0), (13261, 0, 0), (13683, 0, 0)]

theorem chunk1714 : resEqT (outerT3 2 1 1 10 547827694 547794042927721076 547796064863170065
  20121471345 20121471397 gs1714)
    548240349 548207526561381779 548209548982240897 20122224318 20122224369 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
