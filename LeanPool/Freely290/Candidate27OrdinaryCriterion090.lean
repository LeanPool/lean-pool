/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourShiftOptions
public import LeanPool.Freely290.PrimeCosetRefinedTransfer
public import LeanPool.Freely290.Candidate27KernelGrouped090Genus1

/-! # Candidate 27 ordinary criterion 090

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section

namespace Freely290

/-- The candidate 27 ordinary criterion 090 data used in the quadratic-form certificates. -/
def candidate27OrdinaryCriterion090 :
    DetSeventyFourLocalCriterion oneTwoFiveNeighborThirtySevenMatrix 45
    where
  good := PrimeCosetLocalGood [0, 2, 8, 9, 17, 18, 23, 27, 32, 36, 38] 45
  congr x y h := by simp only [PrimeCosetLocalGood, h]
  family hg
    h := by
    rcases h with h | h
    · exact h
    · exact candidate27KernelGrouped090Genus1_represents hg h

end Freely290
