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

/-- Prime counts and logarithm checkpoints from `225097525` through `225498153`. -/
def gs918 : List (ℕ × ℕ × ℕ) := [(13155, 19232102748, 19232102753), (13194, 0, 0), (13271, 0, 0),
  (13041, 0, 0), (12867, 0, 0), (12675, 0, 0), (12252, 0, 0), (12521, 0, 0), (12809, 0, 0), (12599,
  0, 0), (12155, 0, 0), (11964, 0, 0), (12348, 0, 0), (11810, 0, 0), (11656, 0, 0), (11559, 0, 0),
  (11560, 0, 0), (11791, 0, 0), (11694, 0, 0), (11714, 0, 0), (11117, 0, 0), (11060, 0, 0), (11906,
  0, 0), (11541, 0, 0), (11271, 0, 0), (11464, 0, 0), (11445, 0, 0), (11098, 0, 0), (11291, 0, 0),
  (10945, 0, 0), (10233, 0, 0), (10194, 0, 0), (10118, 0, 0), (10310, 0, 0)]

theorem chunk918 : resEqT (outerT3 2 1 1 10 225097525 225080674329944055 225081994397047399
  19232044242 19232044375 gs918)
    225498153 225478295443866937 225479616599265897 19233822460 19233822592 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
