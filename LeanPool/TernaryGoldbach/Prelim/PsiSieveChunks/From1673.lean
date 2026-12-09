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

/-- Prime counts and logarithm checkpoints from `531141796` through `531553979`. -/
def gs1673 : List (ℕ × ℕ × ℕ) := [(11794, 20090561782, 20090561787), (11954, 0, 0), (11794, 0, 0),
  (11954, 0, 0), (12276, 0, 0), (12336, 0, 0), (12959, 0, 0), (13341, 0, 0), (13703, 0, 0), (14124,
  0, 0), (13642, 0, 0), (13301, 0, 0), (13321, 0, 0), (13562, 0, 0), (13461, 0, 0), (14024, 0, 0),
  (14024, 0, 0), (13301, 0, 0), (13120, 0, 0), (12879, 0, 0), (12457, 0, 0), (12537, 0, 0), (12497,
  0, 0), (12397, 0, 0), (12959, 0, 0), (12879, 0, 0), (12538, 0, 0), (12678, 0, 0), (12356, 0, 0),
  (12297, 0, 0), (12819, 0, 0), (12899, 0, 0)]

theorem chunk1673 : resEqT (outerT3 2 1 1 10 531141796 531107497350917048 531109497145713586
  20090539553 20090539606 gs1673)
    531553979 531520606726563860 531522607021420320 20091315286 20091315337 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
