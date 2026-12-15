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

/-- Prime counts and logarithm checkpoints from `693491988` through `693905423`. -/
def gs2069 : List (ℕ × ℕ × ℕ) := [(25284, 20357286700, 20357286705), (25203, 0, 0), (25468, 0, 0),
  (24898, 0, 0), (25468, 0, 0), (26283, 0, 0), (26201, 0, 0), (26323, 0, 0), (26120, 0, 0), (26150,
  0, 0), (26232, 0, 0), (26744, 0, 0), (26289, 0, 0), (25978, 0, 0), (25183, 0, 0), (25611, 0, 0)]

theorem chunk2069 : resEqT (outerT3 2 1 1 10 693491988 693464604273544848 693466874132123703
  20357250224 20357250264 gs2069)
    693905423 693878411764718364 693880682381089503 20357846211 20357846250 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
