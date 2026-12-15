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

/-- Prime counts and logarithm checkpoints from `786948107` through `787360647`. -/
def gs2297 : List (ℕ × ℕ × ℕ) := [(21939, 20483700742, 20483700747), (21549, 0, 0), (21591, 0, 0),
  (22144, 0, 0), (21939, 0, 0), (22143, 0, 0), (22390, 0, 0), (22185, 0, 0), (21795, 0, 0), (21468,
  0, 0), (21386, 0, 0), (21816, 0, 0), (21960, 0, 0), (21468, 0, 0), (21529, 0, 0), (21305, 0, 0),
  (21079, 0, 0), (21795, 0, 0), (21059, 0, 0)]

theorem chunk2297 : resEqT (outerT3 2 1 1 10 786948107 786913941052544482 786916339680934461
  20483672849 20483672885 gs2297)
    787360647 787325217211480301 787327616394191176 20484196939 20484196973 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
