/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelGrouped330Genus1

/-! # Candidate 27 ordinary criterion 330

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 ordinary criterion 330 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion330 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 165
    where
  good :=
    PrimeCosetLocalGood
      [2, 8, 17, 23, 32, 35, 38, 47, 50, 53, 62, 65, 68, 77, 83, 92, 95, 98, 107, 110,
        113, 122, 128, 137, 140, 143, 152, 158]
      165
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases h with h | h
    · exact h
    · exact candidate27KernelGrouped330Genus1_represents hg h

end Freely290
