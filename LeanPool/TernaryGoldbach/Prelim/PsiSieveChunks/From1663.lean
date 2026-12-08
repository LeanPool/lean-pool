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

/-- Prime counts and logarithm checkpoints from `527089455` through `527493185`. -/
def gs1663 : List (ℕ × ℕ × ℕ) := [(11086, 20082901866, 20082901871), (10946, 0, 0), (10965, 0, 0),
  (10343, 0, 0), (10424, 0, 0), (10022, 0, 0), (10202, 0, 0), (10444, 0, 0), (10504, 0, 0), (10564,
  0, 0), (10645, 0, 0), (10483, 0, 0), (10143, 0, 0), (10243, 0, 0), (10664, 0, 0), (10484, 0, 0),
  (10564, 0, 0), (10745, 0, 0), (10846, 0, 0), (10845, 0, 0), (10825, 0, 0), (10605, 0, 0), (10906,
  0, 0), (11709, 0, 0), (11669, 0, 0), (11448, 0, 0), (12050, 0, 0), (12131, 0, 0), (12352, 0, 0),
  (12231, 0, 0), (12392, 0, 0), (12352, 0, 0), (12975, 0, 0), (12994, 0, 0), (13075, 0, 0), (12854,
  0, 0)]

theorem chunk1663 : resEqT (outerT3 2 1 1 10 527089455 527054624565322954 527056619059932054
  20082880809 20082880861 gs1663)
    527493185 527460426806307392 527462421734170699 20083646478 20083646532 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
