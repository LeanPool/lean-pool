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

/-- Prime counts and logarithm checkpoints from `881626036` through `882041130`. -/
def gs2526 : List (ℕ × ℕ × ℕ) := [(23585, 20597305277, 20597305282), (23708, 0, 0), (23358, 0, 0),
  (23564, 0, 0), (23317, 0, 0), (23194, 0, 0), (23646, 0, 0), (23235, 0, 0), (23976, 0, 0), (23585,
  0, 0), (23029, 0, 0), (22534, 0, 0), (22288, 0, 0), (22040, 0, 0), (22514, 0, 0), (22802, 0, 0),
  (22411, 0, 0), (22308, 0, 0)]

theorem chunk2526 : resEqT (outerT3 2 1 1 10 881626036 881590236657835436 881592780184101086
  20597278511 20597278545 gs2526)
    882041130 882003690285770290 882006234337599136 20597749229 20597749261 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
