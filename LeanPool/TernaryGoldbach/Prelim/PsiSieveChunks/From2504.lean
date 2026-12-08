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

/-- Prime counts and logarithm checkpoints from `872533450` through `872946832`. -/
def gs2504 : List (ℕ × ℕ × ℕ) := [(27134, 20586942644, 20586942649), (27752, 0, 0), (26867, 0, 0),
  (27032, 0, 0), (26496, 0, 0), (26846, 0, 0), (26703, 0, 0), (27793, 0, 0), (27814, 0, 0), (27712,
  0, 0), (27814, 0, 0), (28020, 0, 0), (28061, 0, 0), (28556, 0, 0), (28782, 0, 0)]

theorem chunk2504 : resEqT (outerT3 2 1 1 10 872533450 872501507137294622 872504037494958657
  20586911533 20586911566 gs2504)
    872946832 872917099596676101 872919630592516148 20587385196 20587385228 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
