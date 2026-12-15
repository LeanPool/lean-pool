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

/-- Prime counts and logarithm checkpoints from `982099823` through `982516718`. -/
def gs2770 : List (ℕ × ℕ × ℕ) := [(20623, 20705224510, 20705224515), (20726, 0, 0), (20872, 0, 0),
  (20561, 0, 0), (20457, 0, 0), (19878, 0, 0), (19650, 0, 0), (19981, 0, 0), (20582, 0, 0), (20312,
  0, 0), (20810, 0, 0), (20955, 0, 0), (20395, 0, 0), (21058, 0, 0), (21100, 0, 0), (20809, 0, 0),
  (21576, 0, 0), (22446, 0, 0), (22300, 0, 0), (21804, 0, 0)]

theorem chunk2770 : resEqT (outerT3 2 1 1 10 982099823 982057769093584771 982060432317180658
  20705203499 20705203528 gs2770)
    982516718 982476308163351780 982478971816754362 20705627900 20705627934 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
