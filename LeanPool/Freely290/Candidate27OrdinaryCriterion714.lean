/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelGrouped714Genus1

/-! # Candidate 27 ordinary criterion 714

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 ordinary criterion 714 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion714 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 357
    where
  good :=
    PrimeCosetLocalGood
      [3, 5, 6, 12, 14, 17, 20, 24, 27, 41, 45, 48, 54, 56, 62, 68, 75, 80, 90, 96, 108,
        119, 122, 125, 129, 131, 143, 146, 150, 153, 159, 164, 167, 173, 180, 182, 192,
        194, 201, 209, 215, 216, 224, 227, 243, 245, 248, 255, 258, 266, 269, 272, 278,
        279, 299, 300, 306, 311, 318, 320, 329, 335, 350]
      357
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases h with h | h
    · exact h
    · exact candidate27KernelGrouped714Genus1_represents hg h

end Freely290
