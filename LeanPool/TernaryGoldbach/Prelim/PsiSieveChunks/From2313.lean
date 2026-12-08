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

/-- Prime counts and logarithm checkpoints from `793541625` through `793961505`. -/
def gs2313 : List (ℕ × ℕ × ℕ) := [(22132, 20492044441, 20492044446), (22378, 0, 0), (22358, 0, 0),
  (22931, 0, 0), (22993, 0, 0), (24079, 0, 0), (25452, 0, 0), (25432, 0, 0), (25227, 0, 0), (25268,
  0, 0), (25452, 0, 0), (24940, 0, 0), (25965, 0, 0), (25698, 0, 0), (26211, 0, 0), (26764, 0, 0),
  (26600, 0, 0)]

theorem chunk2313 : resEqT (outerT3 2 1 1 10 793541625 793507417675704042 793509825816486760
  20492016535 20492016572 gs2313)
    793961505 793931566569461266 793933975356832735 20492545518 20492545555 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
