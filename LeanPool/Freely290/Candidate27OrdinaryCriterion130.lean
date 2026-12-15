/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelGrouped130Genus1

/-! # Candidate 27 ordinary criterion 130

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 ordinary criterion 130 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion130 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 65
    where
  good :=
    PrimeCosetLocalGood
      [2, 5, 7, 8, 13, 15, 18, 20, 28, 32, 33, 37, 45, 47, 50, 52, 57, 58, 60, 63] 65
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases h with h | h
    · exact h
    · exact candidate27KernelGrouped130Genus1_represents hg h

end Freely290
