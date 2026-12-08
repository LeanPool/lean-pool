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

/-- Prime counts and logarithm checkpoints from `932539932` through `932959132`. -/
def gs2650 : List (ℕ × ℕ × ℕ) := [(21522, 20653445607, 20653445612), (21480, 0, 0), (21398, 0, 0),
  (21129, 0, 0), (20819, 0, 0), (20469, 0, 0), (20964, 0, 0), (20365, 0, 0), (20096, 0, 0), (19725,
  0, 0), (20014, 0, 0), (19519, 0, 0), (20323, 0, 0), (21089, 0, 0), (21480, 0, 0), (21687, 0, 0),
  (22307, 0, 0), (22245, 0, 0), (21584, 0, 0), (20985, 0, 0)]

theorem chunk2650 : resEqT (outerT3 2 1 1 10 932539932 932500379296206861 932502981517536922
  20653422517 20653422545 gs2650)
    932959132 932919544850309458 932922147528586872 20653871937 20653871973 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
