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

/-- Prime counts and logarithm checkpoints from `510894054` through `511301549`. -/
def gs1621 : List (ℕ × ℕ × ℕ) := [(11690, 20051695675, 20051695680), (11430, 0, 0), (10929, 0, 0),
  (11009, 0, 0), (10888, 0, 0), (11029, 0, 0), (11110, 0, 0), (11069, 0, 0), (10708, 0, 0), (10828,
  0, 0), (11170, 0, 0), (11269, 0, 0), (11190, 0, 0), (11129, 0, 0), (11149, 0, 0), (10909, 0, 0),
  (10809, 0, 0), (11029, 0, 0), (11550, 0, 0), (11410, 0, 0), (10969, 0, 0), (10147, 0, 0), (10207,
  0, 0), (10689, 0, 0), (10567, 0, 0), (10589, 0, 0), (10247, 0, 0), (10367, 0, 0), (9806, 0, 0),
  (9565, 0, 0), (9686, 0, 0), (9606, 0, 0), (9525, 0, 0), (9064, 0, 0), (8803, 0, 0), (8864, 0, 0),
  (8884, 0, 0), (8582, 0, 0), (9024, 0, 0)]

theorem chunk1621 : resEqT (outerT3 2 1 1 10 510894054 510860538902593256 510862516184323739
  20051672770 20051672821 gs1621)
    511301549 511266212164279953 511268189862846622 20052470060 20052470122 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
