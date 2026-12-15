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

/-- Prime counts and logarithm checkpoints from `808374138` through `808779730`. -/
def gs2349 : List (ℕ × ℕ × ℕ) := [(26568, 20510568414, 20510568419), (26824, 0, 0), (26732, 0, 0),
  (27426, 0, 0), (27874, 0, 0), (28224, 0, 0), (28002, 0, 0), (27000, 0, 0), (27524, 0, 0), (26496,
  0, 0), (26272, 0, 0), (26726, 0, 0), (26086, 0, 0), (27200, 0, 0), (26638, 0, 0)]

theorem chunk2349 : resEqT (outerT3 2 1 1 10 808374138 808347314502746200 808349745833664497
  20510535535 20510535568 gs2349)
    808779730 808753489277297356 808755921270989864 20511037146 20511037179 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
