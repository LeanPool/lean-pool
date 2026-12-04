/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelGrouped702Genus1

/-! # Candidate 27 ordinary criterion 702

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 ordinary criterion 702 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion702 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 117
    where
  good :=
    PrimeCosetLocalGood
      [0, 2, 5, 8, 9, 11, 18, 20, 26, 27, 32, 36, 41, 44, 45, 47, 50, 54, 59, 63, 65, 71,
        72, 80, 81, 83, 86, 89, 90, 98, 99, 104, 108, 110]
      117
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases h with h | h
    · exact h
    · exact candidate27KernelGrouped702Genus1_represents hg h

end Freely290
